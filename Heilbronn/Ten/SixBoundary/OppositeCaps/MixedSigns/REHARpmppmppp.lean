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

/-! The scalar contradiction of the HA/RE route Rpmppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmppp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨17, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (1,[147, 35]), (-1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 0 2 5 9
def clause : Clause := [[(-1,[25, 379]), (1,[259, 37]), (-1,[59, 237]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(1,[12, 679]), (-1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (1979649/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (-1,[169, 25]), (1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 5 1 0 2 true (351/1000) (66/125) (66/125) (1979649/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 63, 61], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [78, 65, 76, 72, 16], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 2, [73, 63, 72, 65, 14], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 3, [80, 50, 78, 57, 23], ⟨123, true, (160407/1000000)⟩⟩, ⟨.polynomial 4, [81, 49, 76, 58, 24], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 5, [75, 49, 66, 1, 24], ⟨136, true, (94287/1000000)⟩⟩, ⟨.polynomial 6, [70, 50, 67, 53, 25], ⟨156, true, (3391/25000)⟩⟩, ⟨.polynomial 7, [57, 31, 51, 36, 8], ⟨129, true, (102567/1000000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (102567/1000000)⟩, ⟨156, true, (3391/25000)⟩, ⟨136, true, (94287/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨123, true, (160407/1000000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (32903/125000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 32, 2, 35, 7], ⟨139, true, (15303/125000)⟩⟩, ⟨.polynomial 9, [3, 71, 33, 80, 0, 72, 21], ⟨369, true, (26349/200000)⟩⟩, ⟨.polynomial 10, [61, 71, 43, 84, 60, 73, 15], ⟨46, true, (98251/1000000)⟩⟩, ⟨.polynomial 11, [62, 71, 44, 84, 58, 77, 17], ⟨57, true, (139381/1000000)⟩⟩, ⟨.polynomial 12, [62, 69, 56, 77, 61, 71, 30], ⟨146, true, (85459/500000)⟩⟩, ⟨.polynomial 13, [2, 5, 70, 63, 78, 57, 32], ⟨469, true, (93511/500000)⟩⟩, ⟨.polynomial 14, [77, 6, 71, 61, 76, 58, 33], ⟨569, true, (9853/62500)⟩⟩, ⟨.polynomial 15, [82, 53, 75, 57, 81, 54, 31], ⟨147, true, (125117/1000000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (125117/1000000)⟩, ⟨569, true, (9853/62500)⟩, ⟨469, true, (93511/500000)⟩, ⟨146, true, (85459/500000)⟩, ⟨57, true, (139381/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨369, true, (26349/200000)⟩, ⟨139, true, (15303/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 52, 71, 58, 81, 54, 32], ⟨479, true, (98519/1000000)⟩⟩, ⟨.polynomial 17, [15, 51, 79, 70, 89, 55, 21], ⟨37, true, (101427/1000000)⟩⟩, ⟨.polynomial 18, [95, 11, 72, 79, 89, 62, 38], ⟨136, true, (31819/250000)⟩⟩, ⟨.polynomial 19, [96, 44, 73, 74, 17, 53, 35], ⟨279, true, (63303/500000)⟩⟩, ⟨.polynomial 20, [64, 75, 81, 0, 94, 43, 39], ⟨679, true, (10699/100000)⟩⟩, ⟨.polynomial 21, [18, 78, 11], ⟨39, true, (67739/200000)⟩⟩, ⟨.polynomial 22, [11, 83, 9], ⟨14, true, (362169/1000000)⟩⟩, ⟨.polynomial 23, [12, 80, 9], ⟨49, true, (378273/1000000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (378273/1000000)⟩, ⟨14, true, (362169/1000000)⟩, ⟨39, true, (67739/200000)⟩, ⟨679, true, (10699/100000)⟩, ⟨279, true, (63303/500000)⟩, ⟨136, true, (31819/250000)⟩, ⟨37, true, (101427/1000000)⟩, ⟨479, true, (98519/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 85, 17], ⟨15, true, (8041/25000)⟩⟩, ⟨.polynomial 25, [88, 82, 10], ⟨59, true, (10739/31250)⟩⟩, ⟨.polynomial 26, [84, 83, 5], ⟨79, true, (29299/100000)⟩⟩, ⟨.polynomial 27, [75, 7, 10], ⟨249, true, (509/1600)⟩⟩, ⟨.polynomial 28, [103, 37], ⟨27, true, (49501/500000)⟩⟩, ⟨.polynomial 29, [2, 47], ⟨279, true, (130573/1000000)⟩⟩, ⟨.polynomial 30, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [52, 79, 97, 2, 90, 23, 60], ⟨179, true, (94289/1000000)⟩⟩]
def state3 : List Endpoint := [⟨179, true, (94289/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨279, true, (130573/1000000)⟩, ⟨27, true, (49501/500000)⟩, ⟨249, true, (509/1600)⟩, ⟨79, true, (29299/100000)⟩, ⟨59, true, (10739/31250)⟩, ⟨15, true, (8041/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [51, 76, 93, 106, 103, 86, 71], ⟨356, true, (386577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [52, 77, 94, 107, 15, 86, 68], ⟨367, true, (11851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [53, 78, 95, 108, 12, 29, 25], ⟨369, true, (84729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [54, 79, 96, 109, 103, 86, 68], ⟨456, true, (41941/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [55, 80, 97, 110, 13, 86], ⟨146, true, (181617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [56, 81, 98, 111, 13, 9, 66], ⟨469, true, (5063/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [57, 82, 99, 112, 13, 85], ⟨156, true, (144789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [58, 83, 100, 113, 12, 9, 7], ⟨679, true, (144711/1000000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (144711/1000000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨469, true, (5063/25000)⟩, ⟨146, true, (181617/1000000)⟩, ⟨456, true, (41941/250000)⟩, ⟨369, true, (84729/500000)⟩, ⟨367, true, (11851/125000)⟩, ⟨356, true, (386577/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (144711/1000000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨469, true, (5063/25000)⟩, ⟨146, true, (181617/1000000)⟩, ⟨456, true, (41941/250000)⟩, ⟨369, true, (84729/500000)⟩, ⟨367, true, (11851/125000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨59, true, (10739/31250)⟩, ⟨39, true, (67739/200000)⟩, ⟨136, true, (31819/250000)⟩, ⟨37, true, (101427/1000000)⟩, ⟨479, true, (98519/1000000)⟩, ⟨147, true, (125117/1000000)⟩, ⟨57, true, (139381/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨139, true, (15303/125000)⟩, ⟨123, true, (160407/1000000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (32903/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 18, 21, 22, 23, 24, 28, 29, 31, 36, 37, 38, 40, 42, 43, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 96, 97, 99, 101, 103, 106, 109, 111, 112, 114, 115, 116, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [34, 56, 72, 12, 71, 7, 4], ⟨567, true, (8453/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [35, 57, 73, 13, 10, 52, 46], ⟨579, true, (71089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [34, 13, 72, 21, 11, 53, 44], ⟨569, true, (33509/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [32, 4, 73, 74, 82, 69, 21], ⟨236, true, (128707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [33, 5, 74, 75, 82, 68, 67], ⟨246, true, (153959/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [34, 6, 75, 76, 77, 52, 19], ⟨467, true, (3901/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [34, 47, 73, 21, 85, 72, 71], ⟨237, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [34, 4, 75, 78, 81, 17], ⟨36, true, (61181/500000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (61181/500000)⟩, ⟨237, true, (22547/200000)⟩, ⟨467, true, (3901/40000)⟩, ⟨246, true, (153959/500000)⟩, ⟨236, true, (128707/1000000)⟩, ⟨569, true, (33509/200000)⟩, ⟨579, true, (71089/500000)⟩, ⟨567, true, (8453/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [35, 5, 76, 79, 41, 30], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [36, 6, 77, 80, 39, 57, 53], ⟨146, false, (510271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [37, 7, 78, 81, 39, 52], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [38, 8, 79, 82, 39, 32], ⟨568, false, (727131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [38, 65, 72, 5, 88, 4, 83], ⟨67, true, (48313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [38, 60, 73, 75, 72, 16, 14], ⟨167, true, (27981/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 27, 63, 70, 10, 9, 72], ⟨267, true, (24289/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [6, 14, 21, 68, 70, 61, 58], ⟨478, true, (29129/250000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (29129/250000)⟩, ⟨267, true, (24289/200000)⟩, ⟨167, true, (27981/250000)⟩, ⟨67, true, (48313/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨356, false, (735583/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [7, 15, 22, 69, 33, 58, 56], ⟨179, true, (9841/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [39, 15, 66, 70, 96, 37, 92], ⟨27, true, (34249/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [6, 57, 59, 17, 92, 10, 91], ⟨37, true, (30521/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [7, 58, 60, 18, 85, 15, 84], ⟨237, true, (30339/250000)⟩⟩, ⟨.polynomial 31, [29, 55], ⟨259, true, (59571/250000)⟩⟩, ⟨.polynomial 32, [85, 59], ⟨45, true, (36351/200000)⟩⟩, ⟨.polynomial 33, [4, 94, 84], ⟨24, true, (80749/250000)⟩⟩, ⟨.polynomial 34, [15, 93, 34], ⟨13, true, (171319/500000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (171319/500000)⟩, ⟨24, true, (80749/250000)⟩, ⟨45, true, (36351/200000)⟩, ⟨259, true, (59571/250000)⟩, ⟨237, true, (30339/250000)⟩, ⟨37, true, (30521/200000)⟩, ⟨27, true, (34249/250000)⟩, ⟨179, true, (9841/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [16, 92, 29], ⟨39, true, (19241/50000)⟩⟩, ⟨.polynomial 36, [41, 95, 28], ⟨14, true, (93217/250000)⟩⟩, ⟨.polynomial 37, [42, 94, 28], ⟨49, true, (393771/1000000)⟩⟩, ⟨.polynomial 0, [98, 97, 28], ⟨15, true, (330789/1000000)⟩⟩, ⟨.polynomial 38, [99, 96, 25], ⟨59, true, (70709/200000)⟩⟩, ⟨.polynomial 39, [99, 16, 15], ⟨17, true, (6031/20000)⟩⟩, ⟨.polynomial 40, [17, 98, 30], ⟨79, true, (334337/1000000)⟩⟩, ⟨.polynomial 41, [11, 91, 84], ⟨235, true, (76839/250000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (76839/250000)⟩, ⟨79, true, (334337/1000000)⟩, ⟨17, true, (6031/20000)⟩, ⟨59, true, (70709/200000)⟩, ⟨15, true, (330789/1000000)⟩, ⟨49, true, (393771/1000000)⟩, ⟨14, true, (93217/250000)⟩, ⟨39, true, (19241/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (76839/250000)⟩, ⟨79, true, (334337/1000000)⟩, ⟨17, true, (6031/20000)⟩, ⟨59, true, (70709/200000)⟩, ⟨15, true, (330789/1000000)⟩, ⟨49, true, (393771/1000000)⟩, ⟨14, true, (93217/250000)⟩, ⟨39, true, (19241/50000)⟩, ⟨13, true, (171319/500000)⟩, ⟨24, true, (80749/250000)⟩, ⟨45, true, (36351/200000)⟩, ⟨259, true, (59571/250000)⟩, ⟨237, true, (30339/250000)⟩, ⟨37, true, (30521/200000)⟩, ⟨179, true, (9841/100000)⟩, ⟨478, true, (29129/250000)⟩, ⟨267, true, (24289/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨467, true, (3901/40000)⟩, ⟨579, true, (71089/500000)⟩, ⟨369, true, (84729/500000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨136, true, (31819/250000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 26, 30, 37, 39, 40, 43, 48, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [63, 16, 21], ⟨246, true, (31197/100000)⟩⟩, ⟨.polynomial 43, [56, 53, 23], ⟨359, true, (164089/500000)⟩⟩, ⟨.polynomial 44, [23, 17, 45], ⟨468, true, (307041/1000000)⟩⟩, ⟨.polynomial 1, [79, 7, 78, 76, 39], ⟨25, true, (270521/1000000)⟩⟩, ⟨.polynomial 45, [77, 71, 11, 74, 36], ⟨36, true, (64431/500000)⟩⟩, ⟨.polynomial 46, [81, 61, 13, 5, 42], ⟨123, true, (176351/1000000)⟩⟩, ⟨.polynomial 47, [82, 4, 13, 6, 43], ⟨239, true, (42441/250000)⟩⟩, ⟨.polynomial 7, [71, 51, 67, 54, 26], ⟨129, true, (52601/500000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (52601/500000)⟩, ⟨239, true, (42441/250000)⟩, ⟨123, true, (176351/1000000)⟩, ⟨36, true, (64431/500000)⟩, ⟨25, true, (270521/1000000)⟩, ⟨468, true, (307041/1000000)⟩, ⟨359, true, (164089/500000)⟩, ⟨246, true, (31197/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [64, 52, 34, 54, 26], ⟨139, true, (66281/500000)⟩⟩, ⟨.polynomial 48, [69, 12, 53, 5, 1, 79, 42], ⟨269, true, (51381/500000)⟩⟩, ⟨.polynomial 12, [74, 77, 70, 15, 9, 78, 49], ⟨146, true, (195147/1000000)⟩⟩, ⟨.polynomial 49, [67, 78, 37, 14, 35, 79, 46], ⟨156, true, (156719/1000000)⟩⟩, ⟨.polynomial 13, [39, 4, 79, 76, 17, 72, 52], ⟨469, true, (212247/1000000)⟩⟩, ⟨.polynomial 14, [83, 5, 80, 75, 16, 73, 53], ⟨569, true, (17421/100000)⟩⟩, ⟨.polynomial 15, [20, 69, 16, 73, 85, 70, 51], ⟨147, true, (69127/500000)⟩⟩, ⟨.polynomial 16, [86, 13, 16, 74, 20, 70, 52], ⟨479, true, (123713/1000000)⟩⟩]
def state10 : List Endpoint := [⟨479, true, (123713/1000000)⟩, ⟨147, true, (69127/500000)⟩, ⟨569, true, (17421/100000)⟩, ⟨469, true, (212247/1000000)⟩, ⟨156, true, (156719/1000000)⟩, ⟨146, true, (195147/1000000)⟩, ⟨269, true, (51381/500000)⟩, ⟨139, true, (66281/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [92, 4, 16, 85, 89, 76, 57], ⟨136, true, (133939/1000000)⟩⟩, ⟨.polynomial 19, [93, 39, 17, 18, 13, 69, 54], ⟨279, true, (161029/1000000)⟩⟩, ⟨.polynomial 50, [92, 85, 8], ⟨29, true, (144381/500000)⟩⟩, ⟨.polynomial 21, [14, 86, 42], ⟨39, true, (9783/25000)⟩⟩, ⟨.polynomial 22, [47, 89, 9], ⟨14, true, (193199/500000)⟩⟩, ⟨.polynomial 23, [48, 88, 8], ⟨49, true, (201749/500000)⟩⟩, ⟨.polynomial 24, [92, 91, 10], ⟨15, true, (342719/1000000)⟩⟩, ⟨.polynomial 25, [93, 90, 9], ⟨59, true, (36021/100000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (36021/100000)⟩, ⟨15, true, (342719/1000000)⟩, ⟨49, true, (201749/500000)⟩, ⟨14, true, (193199/500000)⟩, ⟨39, true, (9783/25000)⟩, ⟨29, true, (144381/500000)⟩, ⟨279, true, (161029/1000000)⟩, ⟨136, true, (133939/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [87, 6, 8], ⟨249, true, (188871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [65, 85, 94, 99, 98, 25, 81], ⟨356, true, (100691/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [66, 86, 95, 100, 39, 38, 79], ⟨367, true, (55937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [67, 87, 96, 101, 7, 20, 18], ⟨369, true, (49017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [68, 88, 97, 102, 38, 93, 79], ⟨456, true, (16937/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [69, 89, 98, 103, 7, 4, 76], ⟨469, true, (110363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [70, 90, 99, 104, 6, 41, 76], ⟨569, true, (22689/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [71, 91, 100, 105, 32, 13, 45], ⟨679, true, (162471/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (162471/1000000)⟩, ⟨569, true, (22689/125000)⟩, ⟨469, true, (110363/500000)⟩, ⟨456, true, (16937/100000)⟩, ⟨369, true, (49017/250000)⟩, ⟨367, true, (55937/500000)⟩, ⟨356, true, (100691/250000)⟩, ⟨249, true, (188871/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [70, 90, 103, 45, 102, 6, 3], ⟨567, true, (71001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [71, 91, 104, 46, 9, 31, 81], ⟨579, true, (74791/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [67, 22, 103, 104, 110, 34, 28], ⟨236, true, (2699/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 23, 104, 105, 44, 100, 99], ⟨246, true, (63673/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 24, 105, 106, 107, 86, 21], ⟨467, true, (6211/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 6, 104, 107, 110, 17], ⟨36, true, (64889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [69, 93, 99, 50, 112, 0, 108], ⟨67, true, (48771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [69, 89, 100, 102, 99, 28, 27], ⟨167, true, (23071/200000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (23071/200000)⟩, ⟨67, true, (48771/500000)⟩, ⟨36, true, (64889/500000)⟩, ⟨467, true, (6211/62500)⟩, ⟨246, true, (63673/200000)⟩, ⟨236, true, (2699/20000)⟩, ⟨579, true, (74791/500000)⟩, ⟨567, true, (71001/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (23071/200000)⟩, ⟨67, true, (48771/500000)⟩, ⟨36, true, (64889/500000)⟩, ⟨467, true, (6211/62500)⟩, ⟨246, true, (63673/200000)⟩, ⟨236, true, (2699/20000)⟩, ⟨579, true, (74791/500000)⟩, ⟨567, true, (71001/500000)⟩, ⟨679, true, (162471/1000000)⟩, ⟨569, true, (22689/125000)⟩, ⟨469, true, (110363/500000)⟩, ⟨456, true, (16937/100000)⟩, ⟨369, true, (49017/250000)⟩, ⟨367, true, (55937/500000)⟩, ⟨356, true, (100691/250000)⟩, ⟨59, true, (36021/100000)⟩, ⟨15, true, (342719/1000000)⟩, ⟨14, true, (193199/500000)⟩, ⟨29, true, (144381/500000)⟩, ⟨136, true, (133939/1000000)⟩, ⟨479, true, (123713/1000000)⟩, ⟨269, true, (51381/500000)⟩, ⟨139, true, (66281/500000)⟩, ⟨129, true, (52601/500000)⟩, ⟨468, true, (307041/1000000)⟩, ⟨235, true, (76839/250000)⟩, ⟨24, true, (80749/250000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 24, 30, 31, 32, 37, 40, 49, 50, 57, 58, 60, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [33, 20, 56, 62, 79, 26, 18], ⟨27, true, (140917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [34, 21, 57, 63, 6, 5, 22], ⟨267, true, (65923/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 9, 15, 61, 63, 56, 26], ⟨478, true, (120061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [33, 10, 16, 62, 25, 54, 52], ⟨179, true, (100637/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 52, 54, 11, 80, 6, 79], ⟨37, true, (76777/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [33, 53, 55, 12, 30, 10, 74], ⟨237, true, (125781/1000000)⟩⟩, ⟨.polynomial 31, [21, 50], ⟨259, true, (31221/125000)⟩⟩, ⟨.polynomial 33, [6, 81, 73], ⟨24, true, (326917/1000000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (326917/1000000)⟩, ⟨259, true, (31221/125000)⟩, ⟨237, true, (125781/1000000)⟩, ⟨37, true, (76777/500000)⟩, ⟨179, true, (100637/1000000)⟩, ⟨478, true, (120061/1000000)⟩, ⟨267, true, (65923/500000)⟩, ⟨27, true, (140917/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [10, 78, 20], ⟨39, true, (209423/500000)⟩⟩, ⟨.polynomial 37, [41, 79, 19], ⟨49, true, (411977/1000000)⟩⟩, ⟨.polynomial 38, [83, 80, 19], ⟨59, true, (45939/125000)⟩⟩, ⟨.polynomial 39, [83, 12, 11], ⟨17, true, (305897/1000000)⟩⟩, ⟨.polynomial 40, [13, 82, 20], ⟨79, true, (353013/1000000)⟩⟩, ⟨.polynomial 41, [7, 78, 72], ⟨235, true, (311781/1000000)⟩⟩, ⟨.polynomial 42, [80, 12, 17], ⟨246, true, (162111/500000)⟩⟩, ⟨.polynomial 43, [74, 71, 21], ⟨359, true, (167791/500000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (167791/500000)⟩, ⟨246, true, (162111/500000)⟩, ⟨235, true, (311781/1000000)⟩, ⟨79, true, (353013/1000000)⟩, ⟨17, true, (305897/1000000)⟩, ⟨59, true, (45939/125000)⟩, ⟨49, true, (411977/1000000)⟩, ⟨39, true, (209423/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [19, 13, 64], ⟨468, true, (312437/1000000)⟩⟩, ⟨.polynomial 1, [96, 33, 95, 93, 58], ⟨25, true, (136101/500000)⟩⟩, ⟨.polynomial 45, [94, 88, 9, 91, 55], ⟨36, true, (16707/125000)⟩⟩, ⟨.polynomial 47, [98, 3, 10, 5, 61], ⟨239, true, (46149/250000)⟩⟩, ⟨.polynomial 8, [80, 69, 39, 71, 49], ⟨139, true, (133907/1000000)⟩⟩, ⟨.polynomial 51, [85, 11, 70, 13, 44, 53, 60], ⟨269, true, (52493/500000)⟩⟩, ⟨.polynomial 12, [89, 92, 86, 12, 7, 93, 66], ⟨146, true, (100071/500000)⟩⟩, ⟨.polynomial 49, [83, 93, 42, 12, 37, 94, 63], ⟨156, true, (81809/500000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (81809/500000)⟩, ⟨146, true, (100071/500000)⟩, ⟨269, true, (52493/500000)⟩, ⟨139, true, (133907/1000000)⟩, ⟨239, true, (46149/250000)⟩, ⟨36, true, (16707/125000)⟩, ⟨25, true, (136101/500000)⟩, ⟨468, true, (312437/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [41, 83, 12, 87, 98, 84, 66], ⟨147, true, (70151/500000)⟩⟩, ⟨.polynomial 16, [99, 9, 12, 88, 15, 84, 67], ⟨479, true, (64531/500000)⟩⟩, ⟨.polynomial 18, [105, 2, 12, 98, 102, 90, 72], ⟨136, true, (27093/200000)⟩⟩, ⟨.polynomial 19, [106, 33, 13, 14, 9, 83, 69], ⟨279, true, (42581/250000)⟩⟩, ⟨.polynomial 50, [105, 98, 6], ⟨29, true, (145493/500000)⟩⟩, ⟨.polynomial 21, [10, 99, 41], ⟨39, true, (105681/250000)⟩⟩, ⟨.polynomial 22, [62, 102, 7], ⟨14, true, (391393/1000000)⟩⟩, ⟨.polynomial 24, [104, 103, 7], ⟨15, true, (174809/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (174809/500000)⟩, ⟨14, true, (391393/1000000)⟩, ⟨39, true, (105681/250000)⟩, ⟨29, true, (145493/500000)⟩, ⟨279, true, (42581/250000)⟩, ⟨136, true, (27093/200000)⟩, ⟨479, true, (64531/500000)⟩, ⟨147, true, (70151/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (174809/500000)⟩, ⟨14, true, (391393/1000000)⟩, ⟨39, true, (105681/250000)⟩, ⟨29, true, (145493/500000)⟩, ⟨279, true, (42581/250000)⟩, ⟨136, true, (27093/200000)⟩, ⟨479, true, (64531/500000)⟩, ⟨147, true, (70151/500000)⟩, ⟨156, true, (81809/500000)⟩, ⟨146, true, (100071/500000)⟩, ⟨269, true, (52493/500000)⟩, ⟨139, true, (133907/1000000)⟩, ⟨239, true, (46149/250000)⟩, ⟨468, true, (312437/1000000)⟩, ⟨359, true, (167791/500000)⟩, ⟨246, true, (162111/500000)⟩, ⟨235, true, (311781/1000000)⟩, ⟨79, true, (353013/1000000)⟩, ⟨59, true, (45939/125000)⟩, ⟨49, true, (411977/1000000)⟩, ⟨24, true, (326917/1000000)⟩, ⟨259, true, (31221/125000)⟩, ⟨237, true, (125781/1000000)⟩, ⟨37, true, (76777/500000)⟩, ⟨179, true, (100637/1000000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 43, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [66, 4, 6], ⟨249, true, (196193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 65, 73, 78, 77, 17, 61], ⟨356, true, (40529/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [47, 66, 74, 79, 25, 24, 59], ⟨367, true, (113027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [48, 67, 75, 80, 5, 15, 14], ⟨369, true, (206757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [49, 68, 76, 81, 23, 3, 56], ⟨469, true, (225687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [50, 69, 77, 82, 23, 26, 56], ⟨569, true, (185543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [51, 70, 78, 83, 23, 10, 30], ⟨679, true, (33949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [50, 69, 81, 30, 80, 5, 32], ⟨567, true, (71187/500000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (71187/500000)⟩, ⟨679, true, (33949/200000)⟩, ⟨569, true, (185543/1000000)⟩, ⟨469, true, (225687/1000000)⟩, ⟨369, true, (206757/1000000)⟩, ⟨367, true, (113027/1000000)⟩, ⟨356, true, (40529/100000)⟩, ⟨249, true, (196193/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [51, 70, 82, 31, 26, 22, 61], ⟨579, true, (151239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [47, 17, 81, 82, 83, 64, 16], ⟨467, true, (19933/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [47, 4, 80, 83, 86, 12], ⟨36, true, (134203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [48, 5, 81, 84, 90, 27, 23], ⟨236, true, (27347/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 71, 77, 34, 89, 1, 85], ⟨67, true, (12261/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [48, 68, 78, 79, 77, 22, 21], ⟨167, true, (58479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [47, 20, 70, 76, 93, 34, 17], ⟨27, true, (17701/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [48, 21, 71, 77, 3, 30, 25], ⟨267, true, (67309/500000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (67309/500000)⟩, ⟨27, true, (17701/125000)⟩, ⟨167, true, (58479/500000)⟩, ⟨67, true, (12261/125000)⟩, ⟨236, true, (27347/200000)⟩, ⟨36, true, (134203/1000000)⟩, ⟨467, true, (19933/200000)⟩, ⟨579, true, (151239/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 8, 13, 75, 77, 70, 29], ⟨478, true, (120743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [47, 9, 14, 76, 28, 68, 66], ⟨179, true, (100917/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 66, 68, 10, 94, 7, 93], ⟨37, true, (3853/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [47, 67, 69, 11, 35, 7, 88], ⟨237, true, (5063/40000)⟩⟩, ⟨.polynomial 31, [38, 64], ⟨259, true, (254831/1000000)⟩⟩, ⟨.polynomial 33, [6, 95, 87], ⟨24, true, (40951/125000)⟩⟩, ⟨.polynomial 35, [11, 92, 18], ⟨39, true, (10849/25000)⟩⟩, ⟨.polynomial 37, [55, 93, 18], ⟨49, true, (208469/500000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (208469/500000)⟩, ⟨39, true, (10849/25000)⟩, ⟨24, true, (40951/125000)⟩, ⟨259, true, (254831/1000000)⟩, ⟨237, true, (5063/40000)⟩, ⟨37, true, (3853/25000)⟩, ⟨179, true, (100917/1000000)⟩, ⟨478, true, (120743/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [97, 94, 18], ⟨59, true, (371543/1000000)⟩⟩, ⟨.polynomial 39, [97, 12, 11], ⟨17, true, (154023/500000)⟩⟩, ⟨.polynomial 40, [13, 96, 19], ⟨79, true, (360833/1000000)⟩⟩, ⟨.polynomial 41, [7, 92, 86], ⟨235, true, (12503/40000)⟩⟩, ⟨.polynomial 42, [94, 12, 18], ⟨246, true, (327283/1000000)⟩⟩, ⟨.polynomial 43, [88, 85, 20], ⟨359, true, (337239/1000000)⟩⟩, ⟨.polynomial 44, [20, 13, 78], ⟨468, true, (4897/15625)⟩⟩, ⟨.polynomial 1, [110, 31, 109, 107, 72], ⟨25, true, (10927/40000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (10927/40000)⟩, ⟨468, true, (4897/15625)⟩, ⟨359, true, (337239/1000000)⟩, ⟨246, true, (327283/1000000)⟩, ⟨235, true, (12503/40000)⟩, ⟨79, true, (360833/1000000)⟩, ⟨17, true, (154023/500000)⟩, ⟨59, true, (371543/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨25, true, (10927/40000)⟩, ⟨468, true, (4897/15625)⟩, ⟨359, true, (337239/1000000)⟩, ⟨246, true, (327283/1000000)⟩, ⟨235, true, (12503/40000)⟩, ⟨79, true, (360833/1000000)⟩, ⟨17, true, (154023/500000)⟩, ⟨59, true, (371543/1000000)⟩, ⟨49, true, (208469/500000)⟩, ⟨39, true, (10849/25000)⟩, ⟨24, true, (40951/125000)⟩, ⟨259, true, (254831/1000000)⟩, ⟨237, true, (5063/40000)⟩, ⟨37, true, (3853/25000)⟩, ⟨179, true, (100917/1000000)⟩, ⟨27, true, (17701/125000)⟩, ⟨579, true, (151239/1000000)⟩, ⟨369, true, (206757/1000000)⟩, ⟨356, true, (40529/100000)⟩, ⟨14, true, (391393/1000000)⟩, ⟨136, true, (27093/200000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 23, 28, 30, 33, 37, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [72, 66, 9, 69, 33], ⟨36, true, (67893/500000)⟩⟩, ⟨.polynomial 47, [76, 3, 10, 5, 39], ⟨239, true, (190541/1000000)⟩⟩, ⟨.polynomial 8, [58, 47, 22, 49, 27], ⟨139, true, (67107/500000)⟩⟩, ⟨.polynomial 51, [63, 11, 48, 13, 25, 31, 38], ⟨269, true, (26421/250000)⟩⟩, ⟨.polynomial 12, [67, 70, 64, 12, 7, 71, 44], ⟨146, true, (201457/1000000)⟩⟩, ⟨.polynomial 49, [61, 71, 25, 12, 23, 72, 41], ⟨156, true, (165233/1000000)⟩⟩, ⟨.polynomial 15, [25, 61, 12, 65, 76, 62, 44], ⟨147, true, (28227/200000)⟩⟩, ⟨.polynomial 16, [77, 9, 12, 66, 15, 62, 45], ⟨479, true, (65433/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (65433/500000)⟩, ⟨147, true, (28227/200000)⟩, ⟨156, true, (165233/1000000)⟩, ⟨146, true, (201457/1000000)⟩, ⟨269, true, (26421/250000)⟩, ⟨139, true, (67107/500000)⟩, ⟨239, true, (190541/1000000)⟩, ⟨36, true, (67893/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [83, 2, 12, 76, 80, 68, 50], ⟨136, true, (13579/100000)⟩⟩, ⟨.polynomial 19, [84, 25, 13, 14, 9, 61, 47], ⟨279, true, (10857/62500)⟩⟩, ⟨.polynomial 50, [83, 76, 6], ⟨29, true, (72921/250000)⟩⟩, ⟨.polynomial 21, [10, 77, 28], ⟨39, true, (435543/1000000)⟩⟩, ⟨.polynomial 22, [40, 80, 7], ⟨14, true, (98177/250000)⟩⟩, ⟨.polynomial 24, [82, 81, 7], ⟨15, true, (351233/1000000)⟩⟩, ⟨.polynomial 27, [76, 4, 6], ⟨249, true, (198789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [58, 77, 85, 30, 22, 26, 64], ⟨579, true, (76177/500000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (76177/500000)⟩, ⟨249, true, (198789/500000)⟩, ⟨15, true, (351233/1000000)⟩, ⟨14, true, (98177/250000)⟩, ⟨39, true, (435543/1000000)⟩, ⟨29, true, (72921/250000)⟩, ⟨279, true, (10857/62500)⟩, ⟨136, true, (13579/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [57, 76, 84, 89, 88, 20, 72], ⟨356, true, (405743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [58, 77, 85, 90, 30, 29, 70], ⟨367, true, (113319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [59, 78, 86, 91, 6, 16, 15], ⟨369, true, (210959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [60, 79, 87, 92, 27, 4, 67], ⟨469, true, (113933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [61, 80, 88, 93, 27, 31, 67], ⟨569, true, (37499/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [62, 81, 89, 94, 26, 11, 35], ⟨679, true, (172309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [61, 80, 92, 35, 91, 5, 43], ⟨567, true, (142477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [57, 17, 91, 92, 93, 74, 16], ⟨467, true, (49891/500000)⟩⟩]
def state24 : List Endpoint := [⟨467, true, (49891/500000)⟩, ⟨567, true, (142477/1000000)⟩, ⟨679, true, (172309/1000000)⟩, ⟨569, true, (37499/200000)⟩, ⟨469, true, (113933/500000)⟩, ⟨369, true, (210959/1000000)⟩, ⟨367, true, (113319/1000000)⟩, ⟨356, true, (405743/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [57, 3, 90, 93, 96, 12], ⟨36, true, (136009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [58, 4, 91, 94, 100, 29, 23], ⟨236, true, (27537/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [58, 81, 87, 38, 99, 1, 95], ⟨67, true, (98311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [58, 78, 88, 89, 87, 22, 21], ⟨167, true, (117353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [57, 20, 80, 86, 103, 38, 17], ⟨27, true, (28353/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 21, 81, 87, 3, 32, 25], ⟨267, true, (33923/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 7, 12, 85, 87, 80, 31], ⟨478, true, (60433/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [57, 8, 13, 86, 28, 78, 76], ⟨179, true, (50491/500000)⟩⟩]
def state25 : List Endpoint := [⟨179, true, (50491/500000)⟩, ⟨478, true, (60433/500000)⟩, ⟨267, true, (33923/250000)⟩, ⟨27, true, (28353/200000)⟩, ⟨167, true, (117353/1000000)⟩, ⟨67, true, (98311/1000000)⟩, ⟨236, true, (27537/200000)⟩, ⟨36, true, (136009/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨179, true, (50491/500000)⟩, ⟨478, true, (60433/500000)⟩, ⟨267, true, (33923/250000)⟩, ⟨27, true, (28353/200000)⟩, ⟨167, true, (117353/1000000)⟩, ⟨67, true, (98311/1000000)⟩, ⟨236, true, (27537/200000)⟩, ⟨36, true, (136009/1000000)⟩, ⟨467, true, (49891/500000)⟩, ⟨567, true, (142477/1000000)⟩, ⟨679, true, (172309/1000000)⟩, ⟨569, true, (37499/200000)⟩, ⟨469, true, (113933/500000)⟩, ⟨369, true, (210959/1000000)⟩, ⟨356, true, (405743/1000000)⟩, ⟨579, true, (76177/500000)⟩, ⟨15, true, (351233/1000000)⟩, ⟨14, true, (98177/250000)⟩, ⟨136, true, (13579/100000)⟩, ⟨235, true, (12503/40000)⟩, ⟨59, true, (371543/1000000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 23, 36, 39, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [24, 44, 46, 9, 72, 7, 71], ⟨37, true, (154351/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [25, 45, 47, 10, 20, 7, 66], ⟨237, true, (63399/500000)⟩⟩, ⟨.polynomial 31, [22, 42], ⟨259, true, (128813/500000)⟩⟩, ⟨.polynomial 33, [6, 73, 65], ⟨24, true, (65553/200000)⟩⟩, ⟨.polynomial 35, [11, 70, 17], ⟨39, true, (13749/31250)⟩⟩, ⟨.polynomial 37, [33, 71, 17], ⟨49, true, (419117/1000000)⟩⟩, ⟨.polynomial 38, [75, 72, 17], ⟨59, true, (74699/200000)⟩⟩, ⟨.polynomial 39, [75, 12, 11], ⟨17, true, (38583/125000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (38583/125000)⟩, ⟨59, true, (74699/200000)⟩, ⟨49, true, (419117/1000000)⟩, ⟨39, true, (13749/31250)⟩, ⟨24, true, (65553/200000)⟩, ⟨259, true, (128813/500000)⟩, ⟨237, true, (63399/500000)⟩, ⟨37, true, (154351/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [13, 74, 18], ⟨79, true, (18181/50000)⟩⟩, ⟨.polynomial 41, [7, 70, 64], ⟨235, true, (156399/500000)⟩⟩, ⟨.polynomial 42, [72, 12, 18], ⟨246, true, (164237/500000)⟩⟩, ⟨.polynomial 43, [66, 63, 26], ⟨359, true, (169177/500000)⟩⟩, ⟨.polynomial 44, [20, 13, 56], ⟨468, true, (19603/62500)⟩⟩, ⟨.polynomial 1, [88, 29, 87, 85, 50], ⟨25, true, (136701/500000)⟩⟩, ⟨.polynomial 45, [86, 80, 9, 83, 47], ⟨36, true, (136633/1000000)⟩⟩, ⟨.polynomial 47, [90, 3, 10, 5, 53], ⟨239, true, (96457/500000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (96457/500000)⟩, ⟨36, true, (136633/1000000)⟩, ⟨25, true, (136701/500000)⟩, ⟨468, true, (19603/62500)⟩, ⟨359, true, (169177/500000)⟩, ⟨246, true, (164237/500000)⟩, ⟨235, true, (156399/500000)⟩, ⟨79, true, (18181/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [72, 61, 34, 63, 41], ⟨139, true, (3357/25000)⟩⟩, ⟨.polynomial 48, [77, 10, 62, 3, 39, 86, 51], ⟨269, true, (105979/1000000)⟩⟩, ⟨.polynomial 12, [81, 84, 78, 12, 7, 85, 58], ⟨146, true, (20201/100000)⟩⟩, ⟨.polynomial 49, [75, 85, 37, 12, 33, 86, 55], ⟨156, true, (41437/250000)⟩⟩, ⟨.polynomial 15, [37, 75, 12, 79, 90, 76, 58], ⟨147, true, (70681/500000)⟩⟩, ⟨.polynomial 16, [91, 9, 12, 80, 15, 76, 59], ⟨479, true, (16451/125000)⟩⟩, ⟨.polynomial 18, [97, 2, 12, 90, 94, 82, 64], ⟨136, true, (13589/100000)⟩⟩, ⟨.polynomial 19, [98, 38, 13, 14, 9, 75, 61], ⟨279, true, (174941/1000000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (174941/1000000)⟩, ⟨136, true, (13589/100000)⟩, ⟨479, true, (16451/125000)⟩, ⟨147, true, (70681/500000)⟩, ⟨156, true, (41437/250000)⟩, ⟨146, true, (20201/100000)⟩, ⟨269, true, (105979/1000000)⟩, ⟨139, true, (3357/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [97, 90, 6], ⟨29, true, (291979/1000000)⟩⟩, ⟨.polynomial 21, [10, 91, 38], ⟨39, true, (27537/62500)⟩⟩, ⟨.polynomial 22, [54, 94, 7], ⟨14, true, (393261/1000000)⟩⟩, ⟨.polynomial 24, [96, 95, 7], ⟨15, true, (87937/250000)⟩⟩, ⟨.polynomial 27, [90, 4, 6], ⟨249, true, (399549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [72, 91, 99, 32, 22, 26, 78], ⟨579, true, (76497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [71, 90, 98, 103, 102, 20, 86], ⟨356, true, (40587/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [72, 91, 99, 104, 30, 29, 84], ⟨367, true, (113417/1000000)⟩⟩]
def state29 : List Endpoint := [⟨367, true, (113417/1000000)⟩, ⟨356, true, (40587/100000)⟩, ⟨579, true, (76497/500000)⟩, ⟨249, true, (399549/1000000)⟩, ⟨15, true, (87937/250000)⟩, ⟨14, true, (393261/1000000)⟩, ⟨39, true, (27537/62500)⟩, ⟨29, true, (291979/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [73, 92, 100, 105, 6, 16, 15], ⟨369, true, (212589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [74, 93, 101, 106, 27, 4, 81], ⟨469, true, (228757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [75, 94, 102, 107, 27, 31, 81], ⟨569, true, (188513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [76, 95, 103, 108, 26, 11, 35], ⟨679, true, (21651/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [75, 94, 106, 35, 105, 5, 57], ⟨567, true, (142513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [71, 17, 105, 106, 107, 88, 16], ⟨467, true, (49907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 3, 104, 107, 110, 12], ⟨36, true, (136721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [72, 4, 105, 108, 114, 29, 23], ⟨236, true, (138051/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (138051/1000000)⟩, ⟨36, true, (136721/1000000)⟩, ⟨467, true, (49907/500000)⟩, ⟨567, true, (142513/1000000)⟩, ⟨679, true, (21651/125000)⟩, ⟨569, true, (188513/1000000)⟩, ⟨469, true, (228757/1000000)⟩, ⟨369, true, (212589/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨236, true, (138051/1000000)⟩, ⟨36, true, (136721/1000000)⟩, ⟨467, true, (49907/500000)⟩, ⟨567, true, (142513/1000000)⟩, ⟨679, true, (21651/125000)⟩, ⟨569, true, (188513/1000000)⟩, ⟨469, true, (228757/1000000)⟩, ⟨369, true, (212589/1000000)⟩, ⟨367, true, (113417/1000000)⟩, ⟨356, true, (40587/100000)⟩, ⟨579, true, (76497/500000)⟩, ⟨15, true, (87937/250000)⟩, ⟨14, true, (393261/1000000)⟩, ⟨29, true, (291979/1000000)⟩, ⟨136, true, (13589/100000)⟩, ⟨479, true, (16451/125000)⟩, ⟨156, true, (41437/250000)⟩, ⟨146, true, (20201/100000)⟩, ⟨269, true, (105979/1000000)⟩, ⟨139, true, (3357/25000)⟩, ⟨468, true, (19603/62500)⟩, ⟨246, true, (164237/500000)⟩, ⟨235, true, (156399/500000)⟩, ⟨59, true, (74699/200000)⟩, ⟨24, true, (65553/200000)⟩, ⟨237, true, (63399/500000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 20, 21, 22, 23, 27, 29, 30, 33, 36, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [37, 60, 66, 25, 78, 1, 74], ⟨67, true, (98399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [37, 57, 67, 68, 66, 18, 17], ⟨167, true, (117497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [36, 17, 59, 65, 82, 26, 15], ⟨27, true, (17727/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 18, 60, 66, 3, 24, 21], ⟨267, true, (136127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [35, 7, 12, 64, 66, 59, 24], ⟨478, true, (1889/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [36, 8, 13, 65, 24, 57, 55], ⟨179, true, (100997/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 55, 57, 9, 83, 7, 82], ⟨37, true, (77221/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [36, 56, 58, 10, 29, 7, 77], ⟨237, true, (63437/500000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (63437/500000)⟩, ⟨37, true, (77221/500000)⟩, ⟨179, true, (100997/1000000)⟩, ⟨478, true, (1889/15625)⟩, ⟨267, true, (136127/1000000)⟩, ⟨27, true, (17727/125000)⟩, ⟨167, true, (117497/1000000)⟩, ⟨67, true, (98399/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [31, 53], ⟨259, true, (12949/50000)⟩⟩, ⟨.polynomial 33, [6, 84, 76], ⟨24, true, (40977/125000)⟩⟩, ⟨.polynomial 35, [11, 81, 17], ⟨39, true, (44231/100000)⟩⟩, ⟨.polynomial 37, [44, 82, 17], ⟨49, true, (52501/125000)⟩⟩, ⟨.polynomial 38, [86, 83, 17], ⟨59, true, (374513/1000000)⟩⟩, ⟨.polynomial 39, [86, 12, 11], ⟨17, true, (9653/31250)⟩⟩, ⟨.polynomial 40, [13, 85, 18], ⟨79, true, (364607/1000000)⟩⟩, ⟨.polynomial 41, [7, 81, 75], ⟨235, true, (156437/500000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (156437/500000)⟩, ⟨79, true, (364607/1000000)⟩, ⟨17, true, (9653/31250)⟩, ⟨59, true, (374513/1000000)⟩, ⟨49, true, (52501/125000)⟩, ⟨39, true, (44231/100000)⟩, ⟨24, true, (40977/125000)⟩, ⟨259, true, (12949/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [83, 12, 18], ⟨246, true, (328941/1000000)⟩⟩, ⟨.polynomial 43, [77, 74, 27], ⟨359, true, (169497/500000)⟩⟩, ⟨.polynomial 44, [20, 13, 67], ⟨468, true, (31371/100000)⟩⟩, ⟨.polynomial 1, [99, 30, 98, 96, 61], ⟨25, true, (10939/40000)⟩⟩, ⟨.polynomial 45, [97, 91, 9, 94, 58], ⟨36, true, (136963/1000000)⟩⟩, ⟨.polynomial 47, [101, 3, 10, 5, 64], ⟨239, true, (3029/15625)⟩⟩, ⟨.polynomial 8, [83, 72, 36, 74, 52], ⟨139, true, (1343/10000)⟩⟩, ⟨.polynomial 48, [88, 10, 73, 3, 50, 97, 62], ⟨269, true, (106133/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, true, (106133/1000000)⟩, ⟨139, true, (1343/10000)⟩, ⟨239, true, (3029/15625)⟩, ⟨36, true, (136963/1000000)⟩, ⟨25, true, (10939/40000)⟩, ⟨468, true, (31371/100000)⟩, ⟨359, true, (169497/500000)⟩, ⟨246, true, (328941/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 12, [92, 95, 89, 12, 7, 96, 69], ⟨146, true, (202233/1000000)⟩⟩, ⟨.polynomial 49, [86, 96, 39, 12, 34, 97, 66], ⟨156, true, (82987/500000)⟩⟩, ⟨.polynomial 15, [38, 86, 12, 90, 101, 87, 69], ⟨147, true, (141453/1000000)⟩⟩, ⟨.polynomial 16, [102, 9, 12, 91, 15, 87, 70], ⟨479, true, (13191/100000)⟩⟩, ⟨.polynomial 18, [108, 2, 12, 101, 105, 93, 75], ⟨136, true, (13593/100000)⟩⟩, ⟨.polynomial 19, [109, 39, 13, 14, 9, 86, 72], ⟨279, true, (877/5000)⟩⟩, ⟨.polynomial 50, [108, 101, 6], ⟨29, true, (292133/1000000)⟩⟩, ⟨.polynomial 21, [10, 102, 38], ⟨39, true, (55319/125000)⟩⟩]
def state34 : List Endpoint := [⟨39, true, (55319/125000)⟩, ⟨29, true, (292133/1000000)⟩, ⟨279, true, (877/5000)⟩, ⟨136, true, (13593/100000)⟩, ⟨479, true, (13191/100000)⟩, ⟨147, true, (141453/1000000)⟩, ⟨156, true, (82987/500000)⟩, ⟨146, true, (202233/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨39, true, (55319/125000)⟩, ⟨29, true, (292133/1000000)⟩, ⟨279, true, (877/5000)⟩, ⟨136, true, (13593/100000)⟩, ⟨479, true, (13191/100000)⟩, ⟨147, true, (141453/1000000)⟩, ⟨156, true, (82987/500000)⟩, ⟨146, true, (202233/1000000)⟩, ⟨269, true, (106133/1000000)⟩, ⟨139, true, (1343/10000)⟩, ⟨239, true, (3029/15625)⟩, ⟨468, true, (31371/100000)⟩, ⟨246, true, (328941/1000000)⟩, ⟨235, true, (156437/500000)⟩, ⟨79, true, (364607/1000000)⟩, ⟨59, true, (374513/1000000)⟩, ⟨49, true, (52501/125000)⟩, ⟨24, true, (40977/125000)⟩, ⟨259, true, (12949/50000)⟩, ⟨237, true, (63437/500000)⟩, ⟨37, true, (77221/500000)⟩, ⟨179, true, (100997/1000000)⟩, ⟨27, true, (17727/125000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 29, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [30, 70, 7], ⟨14, true, (98371/250000)⟩⟩, ⟨.polynomial 24, [72, 71, 7], ⟨15, true, (175987/500000)⟩⟩, ⟨.polynomial 27, [66, 4, 6], ⟨249, true, (40031/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [48, 67, 75, 25, 18, 21, 54], ⟨579, true, (76657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 66, 74, 79, 78, 17, 62], ⟨356, true, (202957/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [48, 67, 75, 80, 25, 24, 60], ⟨367, true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 68, 76, 81, 6, 16, 15], ⟨369, true, (213223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [50, 69, 77, 82, 23, 4, 57], ⟨469, true, (229111/1000000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (229111/1000000)⟩, ⟨369, true, (213223/1000000)⟩, ⟨367, true, (28363/250000)⟩, ⟨356, true, (202957/500000)⟩, ⟨579, true, (76657/500000)⟩, ⟨249, true, (40031/100000)⟩, ⟨15, true, (175987/500000)⟩, ⟨14, true, (98371/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [51, 70, 78, 83, 23, 26, 57], ⟨569, true, (94511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [52, 71, 79, 84, 23, 11, 30], ⟨679, true, (173527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [51, 70, 82, 30, 81, 5, 33], ⟨567, true, (71263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [47, 17, 81, 82, 83, 64, 16], ⟨467, true, (99827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [47, 3, 80, 83, 86, 12], ⟨36, true, (136997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [48, 4, 81, 84, 90, 26, 23], ⟨236, true, (69097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 71, 77, 33, 89, 1, 85], ⟨67, true, (98433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [48, 68, 78, 79, 77, 22, 21], ⟨167, true, (58779/500000)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (58779/500000)⟩, ⟨67, true, (98433/1000000)⟩, ⟨236, true, (69097/500000)⟩, ⟨36, true, (136997/1000000)⟩, ⟨467, true, (99827/1000000)⟩, ⟨567, true, (71263/500000)⟩, ⟨679, true, (173527/1000000)⟩, ⟨569, true, (94511/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [47, 20, 70, 76, 93, 33, 17], ⟨27, true, (141839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [48, 21, 71, 77, 3, 29, 25], ⟨267, true, (136327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 7, 12, 75, 77, 70, 29], ⟨478, true, (15113/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [47, 8, 13, 76, 28, 68, 66], ⟨179, true, (50501/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 66, 68, 9, 94, 7, 93], ⟨37, true, (154477/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [47, 67, 69, 10, 34, 7, 88], ⟨237, true, (63451/500000)⟩⟩, ⟨.polynomial 31, [37, 64], ⟨259, true, (129843/500000)⟩⟩, ⟨.polynomial 33, [6, 95, 87], ⟨24, true, (327839/1000000)⟩⟩]
def state37 : List Endpoint := [⟨24, true, (327839/1000000)⟩, ⟨259, true, (129843/500000)⟩, ⟨237, true, (63451/500000)⟩, ⟨37, true, (154477/1000000)⟩, ⟨179, true, (50501/500000)⟩, ⟨478, true, (15113/125000)⟩, ⟨267, true, (136327/1000000)⟩, ⟨27, true, (141839/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 35, [11, 92, 17], ⟨39, true, (22161/50000)⟩⟩, ⟨.polynomial 37, [55, 93, 17], ⟨49, true, (210181/500000)⟩⟩, ⟨.polynomial 38, [97, 94, 17], ⟨59, true, (187511/500000)⟩⟩, ⟨.polynomial 39, [97, 12, 11], ⟨17, true, (308991/1000000)⟩⟩, ⟨.polynomial 40, [13, 96, 18], ⟨79, true, (2281/6250)⟩⟩, ⟨.polynomial 41, [7, 92, 86], ⟨235, true, (156451/500000)⟩⟩, ⟨.polynomial 42, [94, 12, 18], ⟨246, true, (164577/500000)⟩⟩, ⟨.polynomial 43, [88, 85, 27], ⟨359, true, (169657/500000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (169657/500000)⟩, ⟨246, true, (164577/500000)⟩, ⟨235, true, (156451/500000)⟩, ⟨79, true, (2281/6250)⟩, ⟨17, true, (308991/1000000)⟩, ⟨59, true, (187511/500000)⟩, ⟨49, true, (210181/500000)⟩, ⟨39, true, (22161/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨359, true, (169657/500000)⟩, ⟨246, true, (164577/500000)⟩, ⟨235, true, (156451/500000)⟩, ⟨79, true, (2281/6250)⟩, ⟨17, true, (308991/1000000)⟩, ⟨59, true, (187511/500000)⟩, ⟨49, true, (210181/500000)⟩, ⟨39, true, (22161/50000)⟩, ⟨24, true, (327839/1000000)⟩, ⟨259, true, (129843/500000)⟩, ⟨237, true, (63451/500000)⟩, ⟨37, true, (154477/1000000)⟩, ⟨179, true, (50501/500000)⟩, ⟨478, true, (15113/125000)⟩, ⟨27, true, (141839/1000000)⟩, ⟨467, true, (99827/1000000)⟩, ⟨369, true, (213223/1000000)⟩, ⟨356, true, (202957/500000)⟩, ⟨579, true, (76657/500000)⟩, ⟨15, true, (175987/500000)⟩, ⟨14, true, (98371/250000)⟩, ⟨136, true, (13593/100000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 25, 27, 28, 30, 31, 35, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [15, 13, 45], ⟨468, true, (313731/1000000)⟩⟩, ⟨.polynomial 1, [77, 20, 76, 74, 39], ⟨25, true, (273507/1000000)⟩⟩, ⟨.polynomial 45, [75, 69, 9, 72, 36], ⟨36, true, (137091/1000000)⟩⟩, ⟨.polynomial 47, [79, 3, 10, 5, 42], ⟨239, true, (194229/1000000)⟩⟩, ⟨.polynomial 8, [61, 50, 25, 52, 30], ⟨139, true, (33577/250000)⟩⟩, ⟨.polynomial 48, [66, 10, 51, 3, 28, 75, 40], ⟨269, true, (106209/1000000)⟩⟩, ⟨.polynomial 12, [70, 73, 67, 12, 7, 74, 47], ⟨146, true, (101163/500000)⟩⟩, ⟨.polynomial 49, [64, 74, 28, 12, 24, 75, 44], ⟨156, true, (519/3125)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (519/3125)⟩, ⟨146, true, (101163/500000)⟩, ⟨269, true, (106209/1000000)⟩, ⟨139, true, (33577/250000)⟩, ⟨239, true, (194229/1000000)⟩, ⟨36, true, (137091/1000000)⟩, ⟨25, true, (273507/1000000)⟩, ⟨468, true, (313731/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [28, 64, 12, 68, 79, 65, 47], ⟨147, true, (14149/100000)⟩⟩, ⟨.polynomial 16, [80, 9, 12, 69, 15, 65, 48], ⟨479, true, (132031/1000000)⟩⟩, ⟨.polynomial 18, [86, 2, 12, 79, 83, 71, 53], ⟨136, true, (33987/250000)⟩⟩, ⟨.polynomial 19, [87, 29, 13, 14, 9, 64, 50], ⟨279, true, (7023/40000)⟩⟩, ⟨.polynomial 50, [86, 79, 6], ⟨29, true, (292209/1000000)⟩⟩, ⟨.polynomial 21, [10, 80, 29], ⟨39, true, (221657/500000)⟩⟩, ⟨.polynomial 22, [43, 83, 7], ⟨14, true, (393577/1000000)⟩⟩, ⟨.polynomial 24, [85, 84, 7], ⟨15, true, (4401/12500)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (4401/12500)⟩, ⟨14, true, (393577/1000000)⟩, ⟨39, true, (221657/500000)⟩, ⟨29, true, (292209/1000000)⟩, ⟨279, true, (7023/40000)⟩, ⟨136, true, (33987/250000)⟩, ⟨479, true, (132031/1000000)⟩, ⟨147, true, (14149/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [79, 4, 6], ⟨249, true, (200303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [61, 80, 88, 31, 22, 26, 67], ⟨579, true, (76739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [60, 79, 87, 92, 91, 20, 75], ⟨356, true, (40593/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [61, 80, 88, 93, 30, 29, 73], ⟨367, true, (56733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [62, 81, 89, 94, 6, 16, 15], ⟨369, true, (6671/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [63, 82, 90, 95, 27, 4, 70], ⟨469, true, (917/4000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [64, 83, 91, 96, 27, 31, 70], ⟨569, true, (189283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [65, 84, 92, 97, 26, 11, 35], ⟨679, true, (173643/1000000)⟩⟩]
def state41 : List Endpoint := [⟨679, true, (173643/1000000)⟩, ⟨569, true, (189283/1000000)⟩, ⟨469, true, (917/4000)⟩, ⟨369, true, (6671/31250)⟩, ⟨367, true, (56733/500000)⟩, ⟨356, true, (40593/100000)⟩, ⟨579, true, (76739/500000)⟩, ⟨249, true, (200303/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [64, 83, 95, 35, 94, 5, 46], ⟨567, true, (142531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [60, 17, 94, 95, 96, 77, 16], ⟨467, true, (12479/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [60, 3, 93, 96, 99, 12], ⟨36, true, (8569/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [61, 4, 94, 97, 103, 29, 23], ⟨236, true, (553/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [61, 84, 90, 38, 102, 1, 98], ⟨67, true, (98447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [61, 81, 91, 92, 90, 22, 21], ⟨167, true, (23517/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [60, 20, 83, 89, 106, 38, 17], ⟨27, true, (2837/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [61, 21, 84, 90, 3, 32, 25], ⟨267, true, (6821/50000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (6821/50000)⟩, ⟨27, true, (2837/20000)⟩, ⟨167, true, (23517/200000)⟩, ⟨67, true, (98447/1000000)⟩, ⟨236, true, (553/4000)⟩, ⟨36, true, (8569/62500)⟩, ⟨467, true, (12479/125000)⟩, ⟨567, true, (142531/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨267, true, (6821/50000)⟩, ⟨27, true, (2837/20000)⟩, ⟨167, true, (23517/200000)⟩, ⟨67, true, (98447/1000000)⟩, ⟨236, true, (553/4000)⟩, ⟨36, true, (8569/62500)⟩, ⟨467, true, (12479/125000)⟩, ⟨567, true, (142531/1000000)⟩, ⟨679, true, (173643/1000000)⟩, ⟨569, true, (189283/1000000)⟩, ⟨469, true, (917/4000)⟩, ⟨369, true, (6671/31250)⟩, ⟨367, true, (56733/500000)⟩, ⟨356, true, (40593/100000)⟩, ⟨579, true, (76739/500000)⟩, ⟨15, true, (4401/12500)⟩, ⟨14, true, (393577/1000000)⟩, ⟨136, true, (33987/250000)⟩, ⟨468, true, (313731/1000000)⟩, ⟨235, true, (156451/500000)⟩, ⟨59, true, (187511/500000)⟩, ⟨456, true, (16937/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 31, 34, 37, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [26, 7, 12, 55, 57, 50, 18], ⟨478, true, (120907/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [25, 45, 47, 8, 73, 6, 72], ⟨37, true, (154491/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [26, 46, 48, 9, 21, 6, 67], ⟨237, true, (1983/15625)⟩⟩, ⟨.polynomial 31, [23, 43], ⟨259, true, (260039/1000000)⟩⟩, ⟨.polynomial 33, [5, 74, 66], ⟨24, true, (6557/20000)⟩⟩, ⟨.polynomial 34, [10, 73, 22], ⟨13, true, (91513/250000)⟩⟩, ⟨.polynomial 35, [11, 72, 17], ⟨39, true, (55447/125000)⟩⟩, ⟨.polynomial 37, [35, 73, 17], ⟨49, true, (420501/1000000)⟩⟩]
def state43 : List Endpoint := [⟨49, true, (420501/1000000)⟩, ⟨39, true, (55447/125000)⟩, ⟨13, true, (91513/250000)⟩, ⟨24, true, (6557/20000)⟩, ⟨259, true, (260039/1000000)⟩, ⟨237, true, (1983/15625)⟩, ⟨37, true, (154491/1000000)⟩, ⟨478, true, (120907/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [77, 74, 17], ⟨59, true, (375283/1000000)⟩⟩, ⟨.polynomial 39, [77, 12, 11], ⟨17, true, (38629/125000)⟩⟩, ⟨.polynomial 40, [13, 76, 18], ⟨79, true, (36509/100000)⟩⟩, ⟨.polynomial 41, [8, 72, 66], ⟨235, true, (19557/62500)⟩⟩, ⟨.polynomial 42, [74, 12, 18], ⟨246, true, (82313/250000)⟩⟩, ⟨.polynomial 43, [68, 65, 27], ⟨359, true, (169739/500000)⟩⟩, ⟨.polynomial 44, [20, 13, 58], ⟨468, true, (313739/1000000)⟩⟩, ⟨.polynomial 1, [90, 30, 89, 87, 52], ⟨25, true, (273521/1000000)⟩⟩]
def state44 : List Endpoint := [⟨25, true, (273521/1000000)⟩, ⟨468, true, (313739/1000000)⟩, ⟨359, true, (169739/500000)⟩, ⟨246, true, (82313/250000)⟩, ⟨235, true, (19557/62500)⟩, ⟨79, true, (36509/100000)⟩, ⟨17, true, (38629/125000)⟩, ⟨59, true, (375283/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [88, 82, 9, 85, 49], ⟨36, true, (137141/1000000)⟩⟩, ⟨.polynomial 47, [92, 3, 10, 5, 55], ⟨239, true, (97189/500000)⟩⟩, ⟨.polynomial 52, [12, 72, 89, 74, 56], ⟨138, true, (297/3125)⟩⟩, ⟨.polynomial 8, [75, 64, 36, 66, 44], ⟨139, true, (16789/125000)⟩⟩, ⟨.polynomial 48, [80, 11, 65, 4, 42, 89, 54], ⟨269, true, (106247/1000000)⟩⟩, ⟨.polynomial 49, [77, 87, 38, 12, 34, 88, 57], ⟨156, true, (41533/250000)⟩⟩, ⟨.polynomial 15, [38, 77, 12, 81, 92, 78, 60], ⟨147, true, (70753/500000)⟩⟩, ⟨.polynomial 16, [93, 9, 12, 82, 15, 78, 61], ⟨479, true, (132081/1000000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (132081/1000000)⟩, ⟨147, true, (70753/500000)⟩, ⟨156, true, (41533/250000)⟩, ⟨269, true, (106247/1000000)⟩, ⟨139, true, (16789/125000)⟩, ⟨138, true, (297/3125)⟩, ⟨239, true, (97189/500000)⟩, ⟨36, true, (137141/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 18, [99, 2, 12, 92, 96, 84, 66], ⟨136, true, (135957/1000000)⟩⟩, ⟨.polynomial 19, [100, 39, 13, 14, 9, 77, 63], ⟨279, true, (35129/200000)⟩⟩, ⟨.polynomial 50, [99, 92, 5], ⟨29, true, (292247/1000000)⟩⟩, ⟨.polynomial 21, [10, 93, 38], ⟨39, true, (443613/1000000)⟩⟩, ⟨.polynomial 27, [90, 2, 4], ⟨249, true, (200363/500000)⟩⟩, ⟨.polynomial 53, [19, 70], ⟨127, true, (89053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [73, 92, 100, 31, 21, 26, 79], ⟨579, true, (3839/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [72, 91, 99, 104, 103, 19, 87], ⟨356, true, (81187/200000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (81187/200000)⟩, ⟨579, true, (3839/25000)⟩, ⟨127, true, (89053/500000)⟩, ⟨249, true, (200363/500000)⟩, ⟨39, true, (443613/1000000)⟩, ⟨29, true, (292247/1000000)⟩, ⟨279, true, (35129/200000)⟩, ⟨136, true, (135957/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨356, true, (81187/200000)⟩, ⟨579, true, (3839/25000)⟩, ⟨127, true, (89053/500000)⟩, ⟨249, true, (200363/500000)⟩, ⟨39, true, (443613/1000000)⟩, ⟨29, true, (292247/1000000)⟩, ⟨136, true, (135957/1000000)⟩, ⟨479, true, (132081/1000000)⟩, ⟨147, true, (70753/500000)⟩, ⟨156, true, (41533/250000)⟩, ⟨269, true, (106247/1000000)⟩, ⟨139, true, (16789/125000)⟩, ⟨138, true, (297/3125)⟩, ⟨239, true, (97189/500000)⟩, ⟨468, true, (313739/1000000)⟩, ⟨246, true, (82313/250000)⟩, ⟨235, true, (19557/62500)⟩, ⟨59, true, (375283/1000000)⟩, ⟨49, true, (420501/1000000)⟩, ⟨24, true, (6557/20000)⟩, ⟨259, true, (260039/1000000)⟩, ⟨237, true, (1983/15625)⟩, ⟨37, true, (154491/1000000)⟩, ⟨456, true, (16937/100000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 23, 24, 27, 28, 29, 30, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [41, 59, 67, 72, 22, 21, 53], ⟨367, true, (113471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [42, 60, 68, 73, 5, 14, 12], ⟨369, true, (21357/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [43, 61, 69, 74, 20, 5, 50], ⟨469, true, (114653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [44, 62, 70, 75, 20, 23, 50], ⟨569, true, (37883/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [43, 61, 73, 26, 72, 4, 27], ⟨567, true, (142533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [40, 14, 72, 73, 74, 56, 13], ⟨467, true, (19967/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [40, 2, 71, 74, 77, 10], ⟨36, true, (68573/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [41, 3, 72, 75, 81, 23, 20], ⟨236, true, (138273/1000000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (138273/1000000)⟩, ⟨36, true, (68573/500000)⟩, ⟨467, true, (19967/200000)⟩, ⟨567, true, (142533/1000000)⟩, ⟨569, true, (37883/200000)⟩, ⟨469, true, (114653/500000)⟩, ⟨369, true, (21357/100000)⟩, ⟨367, true, (113471/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [39, 16, 10, 69, 72, 64, 20], ⟨378, true, (2913/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [39, 16, 61, 66, 83, 28, 14], ⟨27, true, (28371/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 17, 62, 67, 2, 25, 20], ⟨267, true, (8529/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [38, 6, 10, 65, 67, 61, 25], ⟨478, true, (30227/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 56, 58, 7, 83, 5, 82], ⟨37, true, (2414/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [38, 57, 59, 8, 29, 5, 77], ⟨237, true, (126917/1000000)⟩⟩, ⟨.polynomial 31, [31, 54], ⟨259, true, (13011/50000)⟩⟩, ⟨.polynomial 35, [8, 80, 13], ⟨39, true, (110929/250000)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (110929/250000)⟩, ⟨259, true, (13011/50000)⟩, ⟨237, true, (126917/1000000)⟩, ⟨37, true, (2414/15625)⟩, ⟨478, true, (30227/250000)⟩, ⟨267, true, (8529/62500)⟩, ⟨27, true, (28371/200000)⟩, ⟨378, true, (2913/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [45, 81, 13], ⟨49, true, (420557/1000000)⟩⟩, ⟨.polynomial 38, [85, 82, 13], ⟨59, true, (75083/200000)⟩⟩, ⟨.polynomial 41, [4, 78, 72], ⟨235, true, (312917/1000000)⟩⟩, ⟨.polynomial 42, [80, 8, 13], ⟨246, true, (329299/1000000)⟩⟩, ⟨.polynomial 43, [74, 72, 21], ⟨359, true, (8489/25000)⟩⟩, ⟨.polynomial 44, [15, 9, 65], ⟨468, true, (313743/1000000)⟩⟩, ⟨.polynomial 45, [93, 87, 6, 90, 56], ⟨36, true, (137161/1000000)⟩⟩, ⟨.polynomial 47, [97, 2, 7, 4, 61], ⟨239, true, (194439/1000000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (194439/1000000)⟩, ⟨36, true, (137161/1000000)⟩, ⟨468, true, (313743/1000000)⟩, ⟨359, true, (8489/25000)⟩, ⟨246, true, (329299/1000000)⟩, ⟨235, true, (312917/1000000)⟩, ⟨59, true, (75083/200000)⟩, ⟨49, true, (420557/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨239, true, (194439/1000000)⟩, ⟨36, true, (137161/1000000)⟩, ⟨468, true, (313743/1000000)⟩, ⟨246, true, (329299/1000000)⟩, ⟨235, true, (312917/1000000)⟩, ⟨59, true, (75083/200000)⟩, ⟨49, true, (420557/1000000)⟩, ⟨259, true, (13011/50000)⟩, ⟨237, true, (126917/1000000)⟩, ⟨37, true, (2414/15625)⟩, ⟨478, true, (30227/250000)⟩, ⟨27, true, (28371/200000)⟩, ⟨378, true, (2913/31250)⟩, ⟨369, true, (21357/100000)⟩, ⟨356, true, (81187/200000)⟩, ⟨136, true, (135957/1000000)⟩, ⟨456, true, (16937/100000)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 22, 24, 30, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 8, [44, 37, 15, 39, 19], ⟨139, true, (67157/500000)⟩⟩, ⟨.polynomial 12, [52, 55, 49, 7, 4, 56, 33], ⟨146, true, (202381/1000000)⟩⟩, ⟨.polynomial 49, [46, 56, 17, 7, 16, 57, 31], ⟨156, true, (166159/1000000)⟩⟩, ⟨.polynomial 18, [65, 0, 7, 59, 62, 51, 37], ⟨136, true, (135961/1000000)⟩⟩, ⟨.polynomial 21, [5, 58, 17], ⟨39, true, (443731/1000000)⟩⟩, ⟨.polynomial 22, [27, 61, 3], ⟨14, true, (12301/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [41, 56, 64, 17, 11, 13, 46], ⟨579, true, (76801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [40, 55, 63, 67, 66, 11, 51], ⟨356, true, (202969/500000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (202969/500000)⟩, ⟨579, true, (76801/500000)⟩, ⟨14, true, (12301/31250)⟩, ⟨39, true, (443731/1000000)⟩, ⟨136, true, (135961/1000000)⟩, ⟨156, true, (166159/1000000)⟩, ⟨146, true, (202381/1000000)⟩, ⟨139, true, (67157/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [41, 56, 64, 68, 3, 8, 7], ⟨369, true, (21361/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [42, 57, 65, 69, 14, 16, 48], ⟨569, true, (94741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [41, 56, 68, 19, 67, 2, 26], ⟨567, true, (71267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [37, 1, 65, 68, 70, 6], ⟨36, true, (137163/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [38, 2, 66, 69, 74, 16, 12], ⟨236, true, (69141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [38, 56, 62, 21, 73, 1, 70], ⟨67, true, (49227/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [38, 55, 63, 64, 62, 12, 11], ⟨167, true, (117603/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [33, 51, 53, 4, 19, 2, 68], ⟨237, true, (63459/500000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (63459/500000)⟩, ⟨167, true, (117603/1000000)⟩, ⟨67, true, (49227/500000)⟩, ⟨236, true, (69141/500000)⟩, ⟨36, true, (137163/1000000)⟩, ⟨567, true, (71267/500000)⟩, ⟨569, true, (94741/500000)⟩, ⟨369, true, (21361/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [21, 48], ⟨259, true, (260311/1000000)⟩⟩, ⟨.polynomial 35, [5, 71, 8], ⟨39, true, (443773/1000000)⟩⟩, ⟨.polynomial 38, [75, 72, 8], ⟨59, true, (187741/500000)⟩⟩, ⟨.polynomial 39, [75, 5, 4], ⟨17, true, (309057/1000000)⟩⟩, ⟨.polynomial 41, [4, 69, 63], ⟨235, true, (156459/500000)⟩⟩, ⟨.polynomial 43, [64, 63, 14], ⟨359, true, (169801/500000)⟩⟩, ⟨.polynomial 45, [81, 76, 4, 79, 48], ⟨36, true, (137169/1000000)⟩⟩, ⟨.polynomial 47, [85, 1, 5, 2, 53], ⟨239, true, (38893/200000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (38893/200000)⟩, ⟨36, true, (137169/1000000)⟩, ⟨359, true, (169801/500000)⟩, ⟨235, true, (156459/500000)⟩, ⟨17, true, (309057/1000000)⟩, ⟨59, true, (187741/500000)⟩, ⟨39, true, (443773/1000000)⟩, ⟨259, true, (260311/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨239, true, (38893/200000)⟩, ⟨36, true, (137169/1000000)⟩, ⟨235, true, (156459/500000)⟩, ⟨17, true, (309057/1000000)⟩, ⟨59, true, (187741/500000)⟩, ⟨259, true, (260311/1000000)⟩, ⟨567, true, (71267/500000)⟩, ⟨356, true, (202969/500000)⟩, ⟨14, true, (12301/31250)⟩, ⟨136, true, (135961/1000000)⟩, ⟨468, true, (313743/1000000)⟩, ⟨478, true, (30227/250000)⟩, ⟨378, true, (2913/31250)⟩, ⟨45, true, (36351/200000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 3, 4, 5, 7, 13, 16, 18, 20, 26, 34, 36, 41, 42, 44, 45, 47, 50, 51, 52, 53, 54, 57, 58, 60, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [31, 38, 9, 4, 7, 39, 21], ⟨156, true, (41543/250000)⟩⟩, ⟨.polynomial 15, [9, 31, 4, 34, 43, 32, 23], ⟨147, true, (28303/200000)⟩⟩, ⟨.polynomial 18, [48, 1, 4, 42, 45, 36, 26], ⟨136, true, (135963/1000000)⟩⟩, ⟨.polynomial 54, [46, 28, 44, 15, 4, 29, 18], ⟨78, true, (48047/500000)⟩⟩, ⟨.polynomial 55, [46, 0, 15], ⟨48, true, (155001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [28, 39, 45, 49, 9, 10, 32], ⟨569, true, (47379/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [25, 5, 46, 47, 48, 35, 4], ⟨467, true, (24959/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [25, 1, 45, 48, 53, 9, 7], ⟨236, true, (69143/500000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (69143/500000)⟩, ⟨467, true, (24959/250000)⟩, ⟨569, true, (47379/250000)⟩, ⟨48, true, (155001/500000)⟩, ⟨78, true, (48047/500000)⟩, ⟨136, true, (135963/1000000)⟩, ⟨147, true, (28303/200000)⟩, ⟨156, true, (41543/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [22, 33, 34, 14, 10, 0, 45], ⟨237, true, (126919/1000000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (126919/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-155001/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-187741/500000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-156459/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-313743/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-135963/1000000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-126919/1000000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-30227/250000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-309057/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-24959/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (107350321/100000000)
end CoordinateRelation35
def factor35 : Polynomial := [((189/251),[5, 12]), ((8044930571/25100000000),[0, 12]), ((-107350321/100000000),[5]), ((107350321/100000000),[13]), ((-107350321/100000000),[3, 12])]
namespace CoordinateRelation36
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (323761/250000)
end CoordinateRelation36
def factor36 : Polynomial := [((-26264011/62750000),[1, 13]), ((220/251),[5, 12]), ((26264011/62750000),[1, 5]), ((-323761/250000),[5]), ((323761/250000),[13]), ((-323761/250000),[3, 12])]
def factor37 : Polynomial := [((721/1000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (155001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((155001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (187741/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((187741/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (156459/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((156459/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (313743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((313743/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (135963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((135963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (126919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((126919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (30227/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((30227/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (309057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((309057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (24959/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((24959/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := ear_support_clause hs 0 4 5 9 1 true (4263/10000) (3049/10000) (3049/10000) (107350321/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (4263/10000) (36351/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (36351/200000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,9)) :=
      Bracket.read_sound (b := (0,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (2641/5000) (3049/10000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    have hU := hb (⟨124, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨245, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((286071/1000000),(298851/1000000)), ((517597/1000000),(132443/250000)), ((166103/200000),(84269/100000)), ((815759/1000000),(84269/100000)), ((815759/1000000),(84269/100000)), ((20873/25000),(868247/1000000)), ((38881/250000),(172363/1000000)), ((430357/1000000),(91403/200000)), ((580273/1000000),(769003/1000000)), ((350321/1000000),(5173/8000)), ((958201/1000000),1), ((286071/1000000),(320573/1000000)), ((31949/200000),(279327/1000000)), ((881919/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((16829/31250),(220/251)), ((433507/1000000),(220/251)), ((68987/125000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((702049/1000000),1), ((45951/250000),(34597/62500)), ((31/251),(56013/125000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,3,true,(433507/1000000)⟩, ⟨2,4,true,(68987/125000)⟩, ⟨2,12,false,(56013/125000)⟩, ⟨3,2,true,(16829/31250)⟩, ⟨3,11,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(563577/1000000)), ((683441/1000000),(865741/1000000)), ((521077/1000000),(220/251)), ((68987/125000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((855929/1000000),1), ((45951/250000),(259271/500000)), ((31/251),(56013/125000)), ((38477/50000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(563577/1000000)⟩, ⟨4,2,true,(683441/1000000)⟩, ⟨5,2,false,(865741/1000000)⟩, ⟨5,3,true,(119397/250000)⟩, ⟨5,10,true,(855929/1000000)⟩, ⟨6,13,true,(38477/50000)⟩, ⟨7,3,true,(521077/1000000)⟩, ⟨7,11,false,(259271/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(563577/1000000)), ((683441/1000000),(865741/1000000)), ((521077/1000000),(220/251)), ((68987/125000),(220/251)), ((76029/125000),(220/251)), ((31/251),(90459/250000)), ((88279/250000),(297203/500000)), ((10261/25000),(206363/250000)), ((12713/40000),(698887/1000000)), ((855929/1000000),1), ((45951/250000),(259271/500000)), ((31/251),(56013/125000)), ((38477/50000),1)]
def cutGroup2 : List Cut := [⟨8,6,false,(90459/250000)⟩, ⟨8,7,false,(297203/500000)⟩, ⟨9,9,true,(256289/1000000)⟩, ⟨10,8,false,(206363/250000)⟩, ⟨11,8,true,(10261/25000)⟩, ⟨12,9,true,(12713/40000)⟩, ⟨13,9,false,(141283/200000)⟩, ⟨14,9,false,(698887/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((193033/500000),(563577/1000000)), ((683441/1000000),(865741/1000000)), ((521077/1000000),(220/251)), ((68987/125000),(865741/1000000)), ((664937/1000000),(220/251)), ((62213/500000),(230423/1000000)), ((88279/250000),(258983/500000)), ((521167/1000000),(780257/1000000)), ((12713/40000),(698887/1000000)), ((855929/1000000),1), ((45951/250000),(259271/500000)), ((31/251),(56013/125000)), ((38477/50000),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(62213/500000)⟩, ⟨16,8,true,(521167/1000000)⟩, ⟨17,1,true,(193033/500000)⟩, ⟨17,5,true,(664937/1000000)⟩, ⟨17,6,false,(230423/1000000)⟩, ⟨17,7,false,(258983/500000)⟩, ⟨18,8,false,(780257/1000000)⟩, ⟨19,4,false,(865741/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((193881/1000000),(48971/125000)), ((193033/500000),(563577/1000000)), ((683441/1000000),(863759/1000000)), ((75741/125000),(13662/15625)), ((68987/125000),(863759/1000000)), ((664937/1000000),(13662/15625)), ((62213/500000),(230423/1000000)), ((88279/250000),(258983/500000)), ((521167/1000000),(780257/1000000)), ((12713/40000),(698887/1000000)), ((855929/1000000),1), ((193881/1000000),(259271/500000)), ((31/251),(56013/125000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨20,3,true,(75741/125000)⟩, ⟨21,13,true,(211/250)⟩, ⟨22,0,true,(193881/1000000)⟩, ⟨23,11,true,(193881/1000000)⟩, ⟨24,2,false,(863759/1000000)⟩, ⟨25,4,false,(863759/1000000)⟩, ⟨26,3,false,(13662/15625)⟩, ⟨27,5,false,(13662/15625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((38937/200000),(94829/250000)), ((82097/200000),(563577/1000000)), ((683441/1000000),(863759/1000000)), ((75741/125000),(863759/1000000)), ((75741/125000),(863759/1000000)), ((689737/1000000),(13662/15625)), ((62213/500000),(230423/1000000)), ((88279/250000),(258983/500000)), ((521167/1000000),(780257/1000000)), ((12713/40000),(698887/1000000)), ((855929/1000000),1), ((193881/1000000),(259271/500000)), ((68333/500000),(79501/200000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨28,12,true,(68333/500000)⟩, ⟨29,3,false,(863759/1000000)⟩, ⟨29,4,true,(75741/125000)⟩, ⟨30,0,true,(38937/200000)⟩, ⟨0,0,false,(94829/250000)⟩, ⟨0,1,true,(82097/200000)⟩, ⟨0,5,true,(689737/1000000)⟩, ⟨2,12,false,(79501/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((38937/200000),(94829/250000)), ((82097/200000),(550841/1000000)), ((723403/1000000),(858789/1000000)), ((75741/125000),(863759/1000000)), ((75741/125000),(863759/1000000)), ((689737/1000000),(174413/200000)), ((62213/500000),(230423/1000000)), ((88279/250000),(258983/500000)), ((521167/1000000),(780257/1000000)), ((12713/40000),(698887/1000000)), ((896773/1000000),1), ((205173/1000000),(259271/500000)), ((34207/250000),(79501/200000)), ((423277/500000),1)]
def cutGroup6 : List Cut := [⟨31,12,true,(34207/250000)⟩, ⟨3,11,true,(205173/1000000)⟩, ⟨4,1,false,(550841/1000000)⟩, ⟨4,2,true,(723403/1000000)⟩, ⟨5,2,false,(858789/1000000)⟩, ⟨5,10,true,(896773/1000000)⟩, ⟨6,5,false,(174413/200000)⟩, ⟨6,13,true,(423277/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((38937/200000),(298851/1000000)), ((82097/200000),(550841/1000000)), ((723403/1000000),(858789/1000000)), ((75741/125000),(863759/1000000)), ((629681/1000000),(863759/1000000)), ((689737/1000000),(174413/200000)), ((137293/1000000),(230423/1000000)), ((430357/1000000),(258983/500000)), ((521167/1000000),(780257/1000000)), ((350321/1000000),(5173/8000)), ((896773/1000000),1), ((205173/1000000),(505431/1000000)), ((34207/250000),(79501/200000)), ((423277/500000),1)]
def cutGroup7 : List Cut := [⟨7,11,false,(505431/1000000)⟩, ⟨32,6,true,(137293/1000000)⟩, ⟨12,9,true,(350321/1000000)⟩, ⟨13,9,false,(659957/1000000)⟩, ⟨33,0,false,(298851/1000000)⟩, ⟨33,4,true,(629681/1000000)⟩, ⟨33,7,true,(430357/1000000)⟩, ⟨14,9,false,(5173/8000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((38937/200000),(298851/1000000)), ((517597/1000000),(550841/1000000)), ((723403/1000000),(858789/1000000)), ((75741/125000),(863759/1000000)), ((629681/1000000),(858789/1000000)), ((20873/25000),(174413/200000)), ((38881/250000),(172363/1000000)), ((430357/1000000),(91403/200000)), ((580273/1000000),(769003/1000000)), ((350321/1000000),(5173/8000)), ((896773/1000000),1), ((205173/1000000),(505431/1000000)), ((34207/250000),(79501/200000)), ((423277/500000),1)]
def cutGroup8 : List Cut := [⟨15,6,true,(38881/250000)⟩, ⟨16,8,true,(580273/1000000)⟩, ⟨17,1,true,(517597/1000000)⟩, ⟨17,5,true,(20873/25000)⟩, ⟨17,6,false,(172363/1000000)⟩, ⟨17,7,false,(91403/200000)⟩, ⟨18,8,false,(769003/1000000)⟩, ⟨19,4,false,(858789/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((272573/1000000),(298851/1000000)), ((517597/1000000),(273799/500000)), ((207197/250000),(84269/100000)), ((771139/1000000),(863759/1000000)), ((629681/1000000),(858789/1000000)), ((20873/25000),(174413/200000)), ((38881/250000),(172363/1000000)), ((430357/1000000),(91403/200000)), ((580273/1000000),(769003/1000000)), ((350321/1000000),(5173/8000)), ((958201/1000000),1), ((272573/1000000),(505431/1000000)), ((34207/250000),(79501/200000)), ((423277/500000),1)]
def cutGroup9 : List Cut := [⟨20,3,true,(771139/1000000)⟩, ⟨20,10,true,(59267/62500)⟩, ⟨34,10,true,(958201/1000000)⟩, ⟨22,0,true,(272573/1000000)⟩, ⟨22,1,false,(273799/500000)⟩, ⟨22,2,true,(207197/250000)⟩, ⟨23,11,true,(272573/1000000)⟩, ⟨24,2,false,(84269/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((272573/1000000),(298851/1000000)), ((517597/1000000),(273799/500000)), ((207197/250000),(84269/100000)), ((815759/1000000),(863759/1000000)), ((700191/1000000),(84269/100000)), ((20873/25000),(868247/1000000)), ((38881/250000),(172363/1000000)), ((430357/1000000),(91403/200000)), ((580273/1000000),(769003/1000000)), ((350321/1000000),(5173/8000)), ((958201/1000000),1), ((272573/1000000),(320573/1000000)), ((34207/250000),(279327/1000000)), ((423277/500000),1)]
def cutGroup10 : List Cut := [⟨24,3,true,(815759/1000000)⟩, ⟨24,11,false,(320573/1000000)⟩, ⟨25,4,false,(84269/100000)⟩, ⟨26,4,true,(641601/1000000)⟩, ⟨26,12,false,(337917/1000000)⟩, ⟨27,4,true,(700191/1000000)⟩, ⟨27,5,false,(868247/1000000)⟩, ⟨27,12,false,(279327/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((286071/1000000),(298851/1000000)), ((517597/1000000),(531499/1000000)), ((207197/250000),(84269/100000)), ((815759/1000000),(84269/100000)), ((815759/1000000),(84269/100000)), ((20873/25000),(868247/1000000)), ((38881/250000),(172363/1000000)), ((430357/1000000),(91403/200000)), ((580273/1000000),(769003/1000000)), ((350321/1000000),(5173/8000)), ((958201/1000000),1), ((272573/1000000),(320573/1000000)), ((31949/200000),(279327/1000000)), ((881919/1000000),1)]
def cutGroup11 : List Cut := [⟨28,12,true,(1249/8000)⟩, ⟨29,3,false,(84269/100000)⟩, ⟨29,4,true,(815759/1000000)⟩, ⟨35,13,true,(214229/250000)⟩, ⟨36,13,true,(881919/1000000)⟩, ⟨30,0,true,(286071/1000000)⟩, ⟨30,1,false,(531499/1000000)⟩, ⟨31,12,true,(31949/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨3,11,true,(286071/1000000)⟩, ⟨4,1,false,(132443/250000)⟩, ⟨4,2,true,(166103/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor37.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor37 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hCQS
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  exact coordinate_false p hbox hs hstate54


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmppp
