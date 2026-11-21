module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHABoundsR

/-! The scalar contradiction of the HA/EF route Rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmmmp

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

open MixedSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (5,6,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-175250553007/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1259093588947/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-24300434239731/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((24777170417303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5148990955479/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb23 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (5,6,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 5, .hull 6, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  exact ht23

def seeds : List Endpoint := [⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,6) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (5604117/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((5604117/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(-1,[135, 69]), (-1,[159, 36]), (1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (-1,[124, 69]), (1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(-1,[125, 69]), (-1,[159, 26]), (1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(-1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C20.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 19, 17], ⟨157, false, (372179/1000000)⟩⟩, ⟨.polynomial 1, [33, 18, 32, 20, 2], ⟨247, true, (63581/500000)⟩⟩, ⟨.polynomial 2, [28, 19, 27, 21, 3], ⟨347, true, (9419/100000)⟩⟩, ⟨.polynomial 3, [33, 25, 32, 26, 11], ⟨157, true, (109031/1000000)⟩⟩, ⟨.polynomial 4, [34, 19, 33, 20, 3], ⟨259, true, (27869/250000)⟩⟩, ⟨.polynomial 5, [31, 21, 28, 23, 6], ⟨359, true, (108827/1000000)⟩⟩, ⟨.polynomial 6, [48, 22, 44, 26, 16], ⟨149, true, (157257/1000000)⟩⟩, ⟨.polynomial 7, [37, 28, 35, 30, 14], ⟨156, true, (24879/200000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (24879/200000)⟩, ⟨149, true, (157257/1000000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨259, true, (27869/250000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨247, true, (63581/500000)⟩, ⟨157, false, (372179/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 49, 29, 56, 36, 51, 18], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 9, [44, 48, 32, 55, 43, 50, 14], ⟨36, true, (30129/250000)⟩⟩, ⟨.polynomial 10, [33, 47, 26, 0, 4, 49, 12], ⟨56, true, (102301/1000000)⟩⟩, ⟨.polynomial 11, [39, 47, 25, 55, 38, 48, 20], ⟨267, true, (99779/1000000)⟩⟩, ⟨.polynomial 12, [60, 33, 1, 46, 58, 35, 24], ⟨256, true, (71177/500000)⟩⟩, ⟨.polynomial 13, [48, 30, 35, 44, 42, 38, 14], ⟨237, true, (25097/125000)⟩⟩, ⟨.polynomial 14, [43, 7, 29, 45, 9, 31, 15], ⟨279, true, (31363/250000)⟩⟩, ⟨.polynomial 15, [1, 44, 37], ⟨235, true, (48347/125000)⟩⟩]
def state1 : List Endpoint := [⟨235, true, (48347/125000)⟩, ⟨279, true, (31363/250000)⟩, ⟨237, true, (25097/125000)⟩, ⟨256, true, (71177/500000)⟩, ⟨267, true, (99779/1000000)⟩, ⟨56, true, (102301/1000000)⟩, ⟨36, true, (30129/250000)⟩, ⟨236, true, (69211/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 44, 37], ⟨123, true, (162211/500000)⟩⟩, ⟨.polynomial 17, [4, 45, 9], ⟨125, true, (359749/1000000)⟩⟩, ⟨.polynomial 18, [46, 6, 32], ⟨127, true, (285779/1000000)⟩⟩, ⟨.polynomial 19, [3, 25], ⟨234, true, (1259/10000)⟩⟩, ⟨.polynomial 20, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 21, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [32, 14, 61, 11, 72, 6, 5], ⟨236, true, (170267/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [32, 36, 60, 62, 71, 5, 18], ⟨256, true, (35619/200000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (35619/200000)⟩, ⟨236, true, (170267/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (1259/10000)⟩, ⟨127, true, (285779/1000000)⟩, ⟨125, true, (359749/1000000)⟩, ⟨123, true, (162211/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [33, 37, 61, 63, 69, 5, 9], ⟨267, true, (141329/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [34, 38, 62, 64, 65, 21, 40], ⟨567, true, (96439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [34, 48, 55, 12, 8, 49], ⟨157, true, (2197/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [34, 48, 55, 4, 25, 24, 44], ⟨467, true, (97981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [35, 49, 56, 5, 10, 51], ⟨156, true, (125329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 2, 46, 48, 9, 13, 12], ⟨237, true, (202441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [30, 4, 2, 49, 79, 78, 76], ⟨27, true, (5991/50000)⟩⟩, ⟨.polynomial 22, [1, 60, 53], ⟨235, true, (388441/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (388441/1000000)⟩, ⟨27, true, (5991/50000)⟩, ⟨237, true, (202441/1000000)⟩, ⟨156, true, (125329/1000000)⟩, ⟨467, true, (97981/1000000)⟩, ⟨157, true, (2197/20000)⟩, ⟨567, true, (96439/1000000)⟩, ⟨267, true, (141329/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (388441/1000000)⟩, ⟨27, true, (5991/50000)⟩, ⟨156, true, (125329/1000000)⟩, ⟨467, true, (97981/1000000)⟩, ⟨567, true, (96439/1000000)⟩, ⟨267, true, (141329/1000000)⟩, ⟨256, true, (35619/200000)⟩, ⟨236, true, (170267/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨56, true, (102301/1000000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 21, 26, 29, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 71, 72, 78, 79, 80, 81, 82] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 23, [7, 36, 30], ⟨123, true, (356267/1000000)⟩⟩, ⟨.polynomial 24, [7, 37, 3], ⟨125, true, (49553/125000)⟩⟩, ⟨.polynomial 25, [38, 7, 27], ⟨127, true, (327329/1000000)⟩⟩, ⟨.polynomial 26, [32, 6, 7], ⟨456, true, (14371/50000)⟩⟩, ⟨.polynomial 3, [2, 35, 41, 36, 24], ⟨157, true, (5719/50000)⟩⟩, ⟨.polynomial 4, [3, 31, 42, 32, 18], ⟨259, true, (122297/1000000)⟩⟩, ⟨.polynomial 7, [4, 36, 42, 38, 25], ⟨156, true, (130497/1000000)⟩⟩, ⟨.polynomial 9, [7, 49, 39, 51, 6, 17, 25], ⟨36, true, (2268/15625)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (2268/15625)⟩, ⟨156, true, (130497/1000000)⟩, ⟨259, true, (122297/1000000)⟩, ⟨157, true, (5719/50000)⟩, ⟨456, true, (14371/50000)⟩, ⟨127, true, (327329/1000000)⟩, ⟨125, true, (49553/125000)⟩, ⟨123, true, (356267/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 10, [40, 48, 35, 0, 19, 50, 23], ⟨56, true, (52811/500000)⟩⟩, ⟨.polynomial 27, [47, 40, 37, 9, 6, 44, 25], ⟨247, true, (138717/1000000)⟩⟩, ⟨.polynomial 13, [10, 38, 41, 48, 47, 44, 24], ⟨237, true, (21901/100000)⟩⟩, ⟨.polynomial 15, [0, 48, 42], ⟨235, true, (40501/100000)⟩⟩, ⟨.polynomial 17, [18, 48, 5], ⟨125, true, (50199/125000)⟩⟩, ⟨.polynomial 28, [10, 30], ⟨279, true, (3579/25000)⟩⟩, ⟨.polynomial 29, [10, 22], ⟨469, true, (217461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [37, 8, 57, 6, 63, 3, 14], ⟨236, true, (179097/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (179097/1000000)⟩, ⟨469, true, (217461/1000000)⟩, ⟨279, true, (3579/25000)⟩, ⟨125, true, (50199/125000)⟩, ⟨235, true, (40501/100000)⟩, ⟨237, true, (21901/100000)⟩, ⟨247, true, (138717/1000000)⟩, ⟨56, true, (52811/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [37, 40, 56, 58, 62, 3, 10], ⟨256, true, (193251/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [38, 41, 57, 59, 18, 14, 3], ⟨267, true, (33871/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [39, 42, 58, 60, 61, 13, 44], ⟨567, true, (97587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [39, 50, 56, 8, 6, 51], ⟨157, true, (57509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [39, 50, 56, 4, 10, 32, 48], ⟨467, true, (99609/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [40, 51, 57, 5, 8, 53], ⟨156, true, (5249/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 2, 50, 51, 69, 68, 67], ⟨27, true, (1881/15625)⟩⟩, ⟨.polynomial 23, [7, 59, 53], ⟨123, true, (365097/1000000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (365097/1000000)⟩, ⟨27, true, (1881/15625)⟩, ⟨156, true, (5249/40000)⟩, ⟨467, true, (99609/1000000)⟩, ⟨157, true, (57509/500000)⟩, ⟨567, true, (97587/1000000)⟩, ⟨267, true, (33871/200000)⟩, ⟨256, true, (193251/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 24, [7, 60, 2], ⟨125, true, (104369/250000)⟩⟩, ⟨.polynomial 25, [61, 7, 50], ⟨127, true, (71071/200000)⟩⟩, ⟨.polynomial 26, [55, 5, 7], ⟨456, true, (72549/250000)⟩⟩, ⟨.polynomial 3, [2, 58, 64, 59, 47], ⟨157, true, (5849/50000)⟩⟩, ⟨.polynomial 4, [3, 54, 65, 55, 41], ⟨259, true, (127557/1000000)⟩⟩, ⟨.polynomial 7, [4, 59, 65, 61, 48], ⟨156, true, (133463/1000000)⟩⟩, ⟨.polynomial 9, [18, 72, 62, 74, 6, 21, 48], ⟨36, true, (149509/1000000)⟩⟩, ⟨.polynomial 10, [63, 71, 58, 0, 42, 73, 46], ⟨56, true, (106209/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (106209/1000000)⟩, ⟨36, true, (149509/1000000)⟩, ⟨156, true, (133463/1000000)⟩, ⟨259, true, (127557/1000000)⟩, ⟨157, true, (5849/50000)⟩, ⟨456, true, (72549/250000)⟩, ⟨127, true, (71071/200000)⟩, ⟨125, true, (104369/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 27, [70, 63, 60, 20, 6, 67, 48], ⟨247, true, (18053/125000)⟩⟩, ⟨.polynomial 13, [21, 61, 64, 71, 70, 67, 47], ⟨237, true, (22177/100000)⟩⟩, ⟨.polynomial 30, [81, 58, 72, 74, 79, 19, 57], ⟨269, true, (106507/1000000)⟩⟩, ⟨.polynomial 31, [4, 77, 65], ⟨13, true, (335509/1000000)⟩⟩, ⟨.polynomial 15, [2, 73, 67], ⟨235, true, (40777/100000)⟩⟩, ⟨.polynomial 17, [20, 73, 7], ⟨125, true, (209857/500000)⟩⟩, ⟨.polynomial 32, [74, 3, 62], ⟨129, true, (292507/1000000)⟩⟩, ⟨.polynomial 28, [13, 56], ⟨279, true, (155417/1000000)⟩⟩]
def state8 : List Endpoint := [⟨279, true, (155417/1000000)⟩, ⟨129, true, (292507/1000000)⟩, ⟨125, true, (209857/500000)⟩, ⟨235, true, (40777/100000)⟩, ⟨13, true, (335509/1000000)⟩, ⟨269, true, (106507/1000000)⟩, ⟨237, true, (22177/100000)⟩, ⟨247, true, (18053/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨279, true, (155417/1000000)⟩, ⟨129, true, (292507/1000000)⟩, ⟨125, true, (209857/500000)⟩, ⟨235, true, (40777/100000)⟩, ⟨13, true, (335509/1000000)⟩, ⟨237, true, (22177/100000)⟩, ⟨247, true, (18053/125000)⟩, ⟨56, true, (106209/1000000)⟩, ⟨156, true, (133463/1000000)⟩, ⟨259, true, (127557/1000000)⟩, ⟨157, true, (5849/50000)⟩, ⟨456, true, (72549/250000)⟩, ⟨127, true, (71071/200000)⟩, ⟨123, true, (365097/1000000)⟩, ⟨27, true, (1881/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [11, 15], ⟨469, true, (219561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [29, 9, 49, 8, 55, 4, 14], ⟨236, true, (181141/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [29, 32, 48, 50, 54, 4, 11], ⟨256, true, (100071/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [30, 33, 49, 51, 17, 15, 3], ⟨267, true, (178321/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [31, 34, 50, 52, 53, 14, 36], ⟨567, true, (19629/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [31, 42, 48, 10, 7, 43], ⟨157, true, (14657/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [31, 42, 48, 4, 12, 24, 40], ⟨467, true, (100413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [32, 43, 49, 5, 9, 45], ⟨156, true, (133779/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (133779/1000000)⟩, ⟨467, true, (100413/1000000)⟩, ⟨157, true, (14657/125000)⟩, ⟨567, true, (19629/200000)⟩, ⟨267, true, (178321/1000000)⟩, ⟨256, true, (100071/500000)⟩, ⟨236, true, (181141/1000000)⟩, ⟨469, true, (219561/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [28, 2, 42, 43, 61, 60, 59], ⟨27, true, (7541/62500)⟩⟩, ⟨.polynomial 23, [7, 51, 45], ⟨123, true, (367141/1000000)⟩⟩, ⟨.polynomial 24, [7, 52, 2], ⟨125, true, (426921/1000000)⟩⟩, ⟨.polynomial 25, [53, 7, 42], ⟨127, true, (364321/1000000)⟩⟩, ⟨.polynomial 26, [47, 5, 7], ⟨456, true, (145779/500000)⟩⟩, ⟨.polynomial 3, [2, 50, 56, 51, 39], ⟨157, true, (59073/500000)⟩⟩, ⟨.polynomial 4, [3, 46, 57, 47, 33], ⟨259, true, (129917/1000000)⟩⟩, ⟨.polynomial 33, [19, 48, 62, 53, 43], ⟨139, true, (135593/500000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (135593/500000)⟩, ⟨259, true, (129917/1000000)⟩, ⟨157, true, (59073/500000)⟩, ⟨456, true, (145779/500000)⟩, ⟨127, true, (364321/1000000)⟩, ⟨125, true, (426921/1000000)⟩, ⟨123, true, (367141/1000000)⟩, ⟨27, true, (7541/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [5, 52, 58, 54, 41], ⟨156, true, (67397/500000)⟩⟩, ⟨.polynomial 9, [20, 65, 55, 67, 7, 24, 41], ⟨36, true, (150329/1000000)⟩⟩, ⟨.polynomial 10, [56, 64, 51, 0, 35, 66, 39], ⟨56, true, (1329/12500)⟩⟩, ⟨.polynomial 27, [63, 56, 53, 22, 7, 60, 41], ⟨247, true, (7299/50000)⟩⟩, ⟨.polynomial 13, [23, 54, 57, 64, 63, 60, 40], ⟨237, true, (22223/100000)⟩⟩, ⟨.polynomial 34, [11, 53, 5, 64, 22, 58, 40], ⟨239, true, (58149/250000)⟩⟩, ⟨.polynomial 30, [75, 52, 66, 68, 73, 21, 51], ⟨269, true, (53383/500000)⟩⟩, ⟨.polynomial 31, [5, 71, 59], ⟨13, true, (336329/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (336329/1000000)⟩, ⟨269, true, (53383/500000)⟩, ⟨239, true, (58149/250000)⟩, ⟨237, true, (22223/100000)⟩, ⟨247, true, (7299/50000)⟩, ⟨56, true, (1329/12500)⟩, ⟨36, true, (150329/1000000)⟩, ⟨156, true, (67397/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [3, 67, 61], ⟨235, true, (40823/100000)⟩⟩, ⟨.polynomial 17, [22, 67, 8], ⟨125, true, (13373/31250)⟩⟩, ⟨.polynomial 32, [68, 3, 56], ⟨129, true, (146383/500000)⟩⟩, ⟨.polynomial 28, [15, 50], ⟨279, true, (159339/1000000)⟩⟩, ⟨.polynomial 29, [15, 43], ⟨469, true, (13787/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [56, 59, 75, 77, 83, 19, 7], ⟨236, true, (181779/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [57, 60, 76, 78, 82, 4, 15], ⟨256, true, (101627/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [58, 61, 77, 79, 22, 19, 3], ⟨267, true, (90621/500000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (90621/500000)⟩, ⟨256, true, (101627/500000)⟩, ⟨236, true, (181779/1000000)⟩, ⟨469, true, (13787/62500)⟩, ⟨279, true, (159339/1000000)⟩, ⟨129, true, (146383/500000)⟩, ⟨125, true, (13373/31250)⟩, ⟨235, true, (40823/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨267, true, (90621/500000)⟩, ⟨256, true, (101627/500000)⟩, ⟨236, true, (181779/1000000)⟩, ⟨469, true, (13787/62500)⟩, ⟨129, true, (146383/500000)⟩, ⟨125, true, (13373/31250)⟩, ⟨235, true, (40823/100000)⟩, ⟨13, true, (336329/1000000)⟩, ⟨237, true, (22223/100000)⟩, ⟨247, true, (7299/50000)⟩, ⟨56, true, (1329/12500)⟩, ⟨157, true, (59073/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 18, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [24, 27, 43, 45, 46, 11, 29], ⟨567, true, (19679/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [24, 35, 41, 9, 6, 36], ⟨157, true, (1848/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [24, 35, 41, 4, 11, 17, 33], ⟨467, true, (100633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [25, 36, 42, 5, 8, 38], ⟨156, true, (134937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 2, 35, 36, 54, 53, 52], ⟨27, true, (120779/1000000)⟩⟩, ⟨.polynomial 23, [7, 44, 38], ⟨123, true, (367779/1000000)⟩⟩, ⟨.polynomial 24, [7, 45, 2], ⟨125, true, (431191/1000000)⟩⟩, ⟨.polynomial 25, [46, 7, 35], ⟨127, true, (183621/500000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (183621/500000)⟩, ⟨125, true, (431191/1000000)⟩, ⟨123, true, (367779/1000000)⟩, ⟨27, true, (120779/1000000)⟩, ⟨156, true, (134937/1000000)⟩, ⟨467, true, (100633/1000000)⟩, ⟨157, true, (1848/15625)⟩, ⟨567, true, (19679/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [40, 5, 7], ⟨456, true, (73007/250000)⟩⟩, ⟨.polynomial 3, [2, 43, 49, 44, 32], ⟨157, true, (59337/500000)⟩⟩, ⟨.polynomial 4, [3, 39, 50, 40, 26], ⟨259, true, (16373/125000)⟩⟩, ⟨.polynomial 33, [18, 41, 55, 46, 36], ⟨139, true, (135651/500000)⟩⟩, ⟨.polynomial 7, [5, 45, 51, 47, 34], ⟨156, true, (33849/250000)⟩⟩, ⟨.polynomial 9, [19, 58, 48, 60, 7, 23, 34], ⟨36, true, (150509/1000000)⟩⟩, ⟨.polynomial 10, [49, 57, 44, 0, 28, 59, 32], ⟨56, true, (13293/125000)⟩⟩, ⟨.polynomial 27, [56, 49, 46, 21, 7, 53, 34], ⟨247, true, (3661/25000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (3661/25000)⟩, ⟨56, true, (13293/125000)⟩, ⟨36, true, (150509/1000000)⟩, ⟨156, true, (33849/250000)⟩, ⟨139, true, (135651/500000)⟩, ⟨259, true, (16373/125000)⟩, ⟨157, true, (59337/500000)⟩, ⟨456, true, (73007/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [22, 47, 50, 57, 56, 53, 33], ⟨237, true, (222307/1000000)⟩⟩, ⟨.polynomial 34, [11, 46, 5, 57, 21, 51, 33], ⟨239, true, (232849/1000000)⟩⟩, ⟨.polynomial 30, [68, 45, 59, 61, 66, 21, 44], ⟨269, true, (53447/500000)⟩⟩, ⟨.polynomial 31, [5, 64, 52], ⟨13, true, (336509/1000000)⟩⟩, ⟨.polynomial 15, [3, 60, 54], ⟨235, true, (408307/1000000)⟩⟩, ⟨.polynomial 17, [22, 60, 8], ⟨125, true, (8633/20000)⟩⟩, ⟨.polynomial 32, [61, 3, 49], ⟨129, true, (146447/500000)⟩⟩, ⟨.polynomial 28, [15, 43], ⟨279, true, (20077/125000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (20077/125000)⟩, ⟨129, true, (146447/500000)⟩, ⟨125, true, (8633/20000)⟩, ⟨235, true, (408307/1000000)⟩, ⟨13, true, (336509/1000000)⟩, ⟨269, true, (53447/500000)⟩, ⟨239, true, (232849/1000000)⟩, ⟨237, true, (222307/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [15, 36], ⟨469, true, (220947/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [49, 52, 68, 70, 76, 19, 7], ⟨236, true, (18197/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [50, 53, 69, 71, 75, 4, 15], ⟨256, true, (10233/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [51, 54, 70, 72, 22, 19, 3], ⟨267, true, (182213/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [52, 55, 71, 73, 74, 18, 57], ⟨567, true, (98509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [52, 63, 69, 12, 7, 64], ⟨157, true, (11873/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [52, 63, 69, 4, 14, 45, 61], ⟨467, true, (100697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 64, 70, 5, 9, 66], ⟨156, true, (135461/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (135461/1000000)⟩, ⟨467, true, (100697/1000000)⟩, ⟨157, true, (11873/100000)⟩, ⟨567, true, (98509/1000000)⟩, ⟨267, true, (182213/1000000)⟩, ⟨256, true, (10233/50000)⟩, ⟨236, true, (18197/100000)⟩, ⟨469, true, (220947/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨156, true, (135461/1000000)⟩, ⟨467, true, (100697/1000000)⟩, ⟨157, true, (11873/100000)⟩, ⟨567, true, (98509/1000000)⟩, ⟨267, true, (182213/1000000)⟩, ⟨256, true, (10233/50000)⟩, ⟨236, true, (18197/100000)⟩, ⟨469, true, (220947/1000000)⟩, ⟨129, true, (146447/500000)⟩, ⟨235, true, (408307/1000000)⟩, ⟨13, true, (336509/1000000)⟩, ⟨56, true, (13293/125000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 17, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 2, 31, 32, 50, 49, 48], ⟨27, true, (60417/500000)⟩⟩, ⟨.polynomial 23, [7, 40, 34], ⟨123, true, (36797/100000)⟩⟩, ⟨.polynomial 24, [7, 41, 2], ⟨125, true, (433121/1000000)⟩⟩, ⟨.polynomial 25, [42, 7, 31], ⟨127, true, (368213/1000000)⟩⟩, ⟨.polynomial 26, [36, 5, 7], ⟨456, true, (146103/500000)⟩⟩, ⟨.polynomial 3, [2, 39, 45, 40, 28], ⟨157, true, (1858/15625)⟩⟩, ⟨.polynomial 4, [3, 35, 46, 36, 22], ⟨259, true, (65733/500000)⟩⟩, ⟨.polynomial 33, [17, 37, 51, 42, 32], ⟨139, true, (271327/1000000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (271327/1000000)⟩, ⟨259, true, (65733/500000)⟩, ⟨157, true, (1858/15625)⟩, ⟨456, true, (146103/500000)⟩, ⟨127, true, (368213/1000000)⟩, ⟨125, true, (433121/1000000)⟩, ⟨123, true, (36797/100000)⟩, ⟨27, true, (60417/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [5, 41, 47, 43, 30], ⟨156, true, (33917/250000)⟩⟩, ⟨.polynomial 9, [18, 54, 44, 56, 7, 20, 30], ⟨36, true, (18819/125000)⟩⟩, ⟨.polynomial 10, [45, 53, 40, 0, 24, 55, 28], ⟨56, true, (2127/20000)⟩⟩, ⟨.polynomial 27, [52, 45, 42, 20, 7, 49, 30], ⟨247, true, (29317/200000)⟩⟩, ⟨.polynomial 13, [21, 43, 46, 53, 52, 49, 29], ⟨237, true, (2779/12500)⟩⟩, ⟨.polynomial 34, [11, 42, 5, 53, 21, 47, 29], ⟨239, true, (46587/200000)⟩⟩, ⟨.polynomial 30, [64, 41, 55, 57, 62, 21, 40], ⟨269, true, (106937/1000000)⟩⟩, ⟨.polynomial 31, [5, 60, 48], ⟨13, true, (42069/125000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (42069/125000)⟩, ⟨269, true, (106937/1000000)⟩, ⟨239, true, (46587/200000)⟩, ⟨237, true, (2779/12500)⟩, ⟨247, true, (29317/200000)⟩, ⟨56, true, (2127/20000)⟩, ⟨36, true, (18819/125000)⟩, ⟨156, true, (33917/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [3, 56, 50], ⟨235, true, (1276/3125)⟩⟩, ⟨.polynomial 17, [22, 56, 8], ⟨125, true, (27083/62500)⟩⟩, ⟨.polynomial 32, [57, 3, 45], ⟨129, true, (292937/1000000)⟩⟩, ⟨.polynomial 28, [15, 39], ⟨279, true, (161041/1000000)⟩⟩, ⟨.polynomial 29, [15, 32], ⟨469, true, (110541/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [45, 48, 64, 66, 72, 19, 7], ⟨236, true, (18203/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [46, 49, 65, 67, 71, 4, 15], ⟨256, true, (41059/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [47, 50, 66, 68, 22, 19, 3], ⟨267, true, (182543/1000000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (182543/1000000)⟩, ⟨256, true, (41059/200000)⟩, ⟨236, true, (18203/100000)⟩, ⟨469, true, (110541/500000)⟩, ⟨279, true, (161041/1000000)⟩, ⟨129, true, (292937/1000000)⟩, ⟨125, true, (27083/62500)⟩, ⟨235, true, (1276/3125)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [48, 51, 67, 69, 70, 18, 53], ⟨567, true, (308/3125)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [48, 59, 65, 12, 7, 60], ⟨157, true, (59469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [48, 59, 65, 4, 14, 41, 57], ⟨467, true, (50359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [49, 60, 66, 5, 9, 62], ⟨156, true, (135697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [45, 2, 59, 60, 78, 77, 76], ⟨27, true, (6043/50000)⟩⟩, ⟨.polynomial 23, [7, 68, 62], ⟨123, true, (36803/100000)⟩⟩, ⟨.polynomial 24, [7, 69, 2], ⟨125, true, (54249/125000)⟩⟩, ⟨.polynomial 25, [70, 7, 59], ⟨127, true, (368543/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (368543/1000000)⟩, ⟨125, true, (54249/125000)⟩, ⟨123, true, (36803/100000)⟩, ⟨27, true, (6043/50000)⟩, ⟨156, true, (135697/1000000)⟩, ⟨467, true, (50359/500000)⟩, ⟨157, true, (59469/500000)⟩, ⟨567, true, (308/3125)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨127, true, (368543/1000000)⟩, ⟨125, true, (54249/125000)⟩, ⟨123, true, (36803/100000)⟩, ⟨27, true, (6043/50000)⟩, ⟨467, true, (50359/500000)⟩, ⟨567, true, (308/3125)⟩, ⟨256, true, (41059/200000)⟩, ⟨469, true, (110541/500000)⟩, ⟨129, true, (292937/1000000)⟩, ⟨235, true, (1276/3125)⟩, ⟨13, true, (42069/125000)⟩, ⟨56, true, (2127/20000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 16, 21, 44, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [30, 4, 5], ⟨456, true, (146139/500000)⟩⟩, ⟨.polynomial 3, [2, 33, 39, 34, 22], ⟨157, true, (5951/50000)⟩⟩, ⟨.polynomial 4, [3, 29, 40, 30, 17], ⟨259, true, (32921/250000)⟩⟩, ⟨.polynomial 33, [13, 31, 45, 36, 26], ⟨139, true, (271333/1000000)⟩⟩, ⟨.polynomial 7, [5, 35, 41, 37, 24], ⟨156, true, (135791/1000000)⟩⟩, ⟨.polynomial 9, [14, 48, 38, 50, 7, 16, 24], ⟨36, true, (37641/250000)⟩⟩, ⟨.polynomial 35, [7, 47, 34, 51, 3, 49, 24], ⟨56, true, (4257/40000)⟩⟩, ⟨.polynomial 27, [46, 39, 36, 16, 7, 43, 24], ⟨247, true, (146633/1000000)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (146633/1000000)⟩, ⟨56, true, (4257/40000)⟩, ⟨36, true, (37641/250000)⟩, ⟨156, true, (135791/1000000)⟩, ⟨139, true, (271333/1000000)⟩, ⟨259, true, (32921/250000)⟩, ⟨157, true, (5951/50000)⟩, ⟨456, true, (146139/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [17, 37, 40, 47, 46, 43, 24], ⟨237, true, (111161/500000)⟩⟩, ⟨.polynomial 34, [11, 36, 5, 47, 17, 41, 24], ⟨239, true, (116481/500000)⟩⟩, ⟨.polynomial 30, [58, 35, 49, 51, 56, 17, 34], ⟨269, true, (53477/500000)⟩⟩, ⟨.polynomial 31, [5, 54, 42], ⟨13, true, (84141/250000)⟩⟩, ⟨.polynomial 15, [3, 50, 44], ⟨235, true, (204161/500000)⟩⟩, ⟨.polynomial 17, [19, 50, 8], ⟨125, true, (217043/500000)⟩⟩, ⟨.polynomial 32, [51, 3, 39], ⟨129, true, (146477/500000)⟩⟩, ⟨.polynomial 28, [15, 33], ⟨279, true, (32237/200000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (32237/200000)⟩, ⟨129, true, (146477/500000)⟩, ⟨125, true, (217043/500000)⟩, ⟨235, true, (204161/500000)⟩, ⟨13, true, (84141/250000)⟩, ⟨269, true, (53477/500000)⟩, ⟨239, true, (116481/500000)⟩, ⟨237, true, (111161/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [15, 28], ⟨469, true, (221137/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [39, 42, 58, 60, 66, 19, 7], ⟨236, true, (5689/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [40, 43, 59, 61, 65, 4, 15], ⟨256, true, (102791/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [41, 44, 60, 62, 22, 19, 3], ⟨267, true, (9133/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [42, 45, 61, 63, 64, 18, 47], ⟨567, true, (98583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [42, 53, 59, 12, 7, 54], ⟨157, true, (119031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [42, 53, 59, 4, 14, 36, 51], ⟨467, true, (4029/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [43, 54, 60, 5, 9, 56], ⟨156, true, (33951/250000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (33951/250000)⟩, ⟨467, true, (4029/40000)⟩, ⟨157, true, (119031/1000000)⟩, ⟨567, true, (98583/1000000)⟩, ⟨267, true, (9133/50000)⟩, ⟨256, true, (102791/500000)⟩, ⟨236, true, (5689/31250)⟩, ⟨469, true, (221137/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [40, 2, 53, 54, 72, 71, 70], ⟨27, true, (120871/1000000)⟩⟩, ⟨.polynomial 23, [7, 62, 56], ⟨123, true, (23003/62500)⟩⟩, ⟨.polynomial 24, [7, 63, 2], ⟨125, true, (217193/500000)⟩⟩, ⟨.polynomial 25, [64, 7, 53], ⟨127, true, (18433/50000)⟩⟩, ⟨.polynomial 26, [58, 5, 7], ⟨456, true, (73077/250000)⟩⟩, ⟨.polynomial 4, [2, 56, 67, 57, 44], ⟨259, true, (131783/1000000)⟩⟩, ⟨.polynomial 33, [18, 58, 72, 63, 53], ⟨139, true, (54267/200000)⟩⟩, ⟨.polynomial 7, [4, 62, 68, 64, 51], ⟨156, true, (67923/500000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (67923/500000)⟩, ⟨139, true, (54267/200000)⟩, ⟨259, true, (131783/1000000)⟩, ⟨456, true, (73077/250000)⟩, ⟨127, true, (18433/50000)⟩, ⟨125, true, (217193/500000)⟩, ⟨123, true, (23003/62500)⟩, ⟨27, true, (120871/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨156, true, (67923/500000)⟩, ⟨139, true, (54267/200000)⟩, ⟨259, true, (131783/1000000)⟩, ⟨456, true, (73077/250000)⟩, ⟨127, true, (18433/50000)⟩, ⟨123, true, (23003/62500)⟩, ⟨27, true, (120871/1000000)⟩, ⟨256, true, (102791/500000)⟩, ⟨469, true, (221137/1000000)⟩, ⟨129, true, (146477/500000)⟩, ⟨235, true, (204161/500000)⟩, ⟨237, true, (111161/500000)⟩, ⟨56, true, (4257/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 7, 13, 15, 17, 19, 23, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [10, 43, 34, 44, 5, 12, 20], ⟨36, true, (150599/1000000)⟩⟩, ⟨.polynomial 34, [6, 29, 2, 39, 10, 34, 17], ⟨239, true, (58243/250000)⟩⟩, ⟨.polynomial 30, [49, 28, 41, 43, 47, 10, 27], ⟨269, true, (106961/1000000)⟩⟩, ⟨.polynomial 31, [2, 46, 35], ⟨13, true, (336599/1000000)⟩⟩, ⟨.polynomial 17, [11, 41, 4], ⟨125, true, (108607/250000)⟩⟩, ⟨.polynomial 32, [42, 2, 31], ⟨129, true, (292961/1000000)⟩⟩, ⟨.polynomial 28, [10, 25], ⟨279, true, (40309/250000)⟩⟩, ⟨.polynomial 29, [10, 20], ⟨469, true, (221159/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (221159/1000000)⟩, ⟨279, true, (40309/250000)⟩, ⟨129, true, (292961/1000000)⟩, ⟨125, true, (108607/250000)⟩, ⟨13, true, (336599/1000000)⟩, ⟨269, true, (106961/1000000)⟩, ⟨239, true, (58243/250000)⟩, ⟨36, true, (150599/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [31, 34, 49, 51, 56, 13, 6], ⟨236, true, (91027/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [32, 35, 50, 52, 55, 4, 11], ⟨256, true, (12857/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [33, 36, 51, 53, 16, 14, 3], ⟨267, true, (91351/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [33, 44, 49, 22, 6, 45], ⟨157, true, (119073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [33, 44, 49, 3, 7, 46], ⟨156, true, (33963/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [30, 1, 43, 44, 60, 59, 58], ⟨27, true, (30219/250000)⟩⟩, ⟨.polynomial 23, [5, 51, 46], ⟨123, true, (184027/500000)⟩⟩, ⟨.polynomial 24, [5, 52, 2], ⟨125, true, (108641/250000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (108641/250000)⟩, ⟨123, true, (184027/500000)⟩, ⟨27, true, (30219/250000)⟩, ⟨156, true, (33963/250000)⟩, ⟨157, true, (119073/1000000)⟩, ⟨267, true, (91351/500000)⟩, ⟨256, true, (12857/62500)⟩, ⟨236, true, (91027/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [53, 5, 43], ⟨127, true, (184351/500000)⟩⟩, ⟨.polynomial 4, [1, 45, 55, 46, 33], ⟨259, true, (131827/1000000)⟩⟩, ⟨.polynomial 33, [14, 47, 60, 52, 42], ⟨139, true, (13567/50000)⟩⟩, ⟨.polynomial 7, [3, 51, 56, 53, 40], ⟨156, true, (135871/1000000)⟩⟩, ⟨.polynomial 27, [59, 53, 50, 30, 3, 56, 38], ⟨247, true, (4583/31250)⟩⟩, ⟨.polynomial 34, [6, 49, 2, 59, 15, 54, 37], ⟨239, true, (14561/62500)⟩⟩, ⟨.polynomial 30, [69, 48, 61, 63, 67, 14, 47], ⟨269, true, (26741/250000)⟩⟩, ⟨.polynomial 17, [13, 60, 3], ⟨125, true, (434583/1000000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (434583/1000000)⟩, ⟨269, true, (26741/250000)⟩, ⟨239, true, (14561/62500)⟩, ⟨247, true, (4583/31250)⟩, ⟨156, true, (135871/1000000)⟩, ⟨139, true, (13567/50000)⟩, ⟨259, true, (131827/1000000)⟩, ⟨127, true, (184351/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨125, true, (434583/1000000)⟩, ⟨269, true, (26741/250000)⟩, ⟨239, true, (14561/62500)⟩, ⟨247, true, (4583/31250)⟩, ⟨139, true, (13567/50000)⟩, ⟨259, true, (131827/1000000)⟩, ⟨127, true, (184351/500000)⟩, ⟨123, true, (184027/500000)⟩, ⟨27, true, (30219/250000)⟩, ⟨235, true, (204161/500000)⟩, ⟨237, true, (111161/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 9, 10, 34, 35, 38, 39, 43, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [27, 1, 17], ⟨129, true, (73241/250000)⟩⟩, ⟨.polynomial 28, [7, 14], ⟨279, true, (32251/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [18, 19, 32, 34, 38, 9, 4], ⟨236, true, (22757/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [19, 20, 33, 35, 38, 3, 8], ⟨256, true, (20577/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [20, 21, 34, 36, 12, 10, 2], ⟨267, true, (91359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [20, 29, 33, 15, 4, 9, 25], ⟨179, true, (139723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [20, 29, 33, 3, 9, 18, 27], ⟨467, true, (12591/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [21, 30, 34, 4, 7, 32], ⟨156, true, (67937/500000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (67937/500000)⟩, ⟨467, true, (12591/125000)⟩, ⟨179, true, (139723/1000000)⟩, ⟨267, true, (91359/500000)⟩, ⟨256, true, (20577/100000)⟩, ⟨236, true, (22757/125000)⟩, ⟨279, true, (32251/200000)⟩, ⟨129, true, (73241/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [5, 35, 31], ⟨123, true, (46007/125000)⟩⟩, ⟨.polynomial 24, [5, 36, 1], ⟨125, true, (108661/250000)⟩⟩, ⟨.polynomial 25, [37, 5, 28], ⟨127, true, (184359/500000)⟩⟩, ⟨.polynomial 3, [1, 35, 39, 36, 26], ⟨157, true, (1191/10000)⟩⟩, ⟨.polynomial 36, [1, 42, 6, 45, 10, 44, 25], ⟨67, true, (54103/500000)⟩⟩, ⟨.polynomial 37, [45, 0, 31], ⟨17, true, (147103/500000)⟩⟩, ⟨.polynomial 38, [36, 35, 2], ⟨145, true, (3051/10000)⟩⟩, ⟨.polynomial 39, [0], ⟨134, false, (6949/10000)⟩⟩]
def state29 : List Endpoint := [⟨134, false, (6949/10000)⟩, ⟨145, true, (3051/10000)⟩, ⟨17, true, (147103/500000)⟩, ⟨67, true, (54103/500000)⟩, ⟨157, true, (1191/10000)⟩, ⟨127, true, (184359/500000)⟩, ⟨125, true, (108661/250000)⟩, ⟨123, true, (46007/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-204161/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-46007/125000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((6949/10000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-147103/500000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-12591/125000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (204161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((204161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (46007/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((46007/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (6949/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((6949/10000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (147103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((147103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (12591/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((12591/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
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
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((134057/1000000),(166813/1000000)), ((2216/15625),(76983/500000)), ((710517/1000000),(832439/1000000)), ((455319/1000000),(172269/250000)), ((710517/1000000),(832439/1000000)), ((87133/125000),(156761/200000)), ((164067/1000000),(41989/250000)), ((511321/1000000),(532809/1000000)), ((566367/1000000),(758297/1000000)), ((36437/62500),(156761/200000)), ((856427/1000000),1), ((134057/1000000),(183907/500000)), ((266043/500000),(570593/1000000)), ((944663/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(7134/15625)), ((8491/15625),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((89233/125000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨0,12,true,(370523/1000000)⟩, ⟨1,1,false,(468173/1000000)⟩, ⟨1,2,true,(531827/1000000)⟩, ⟨2,1,false,(7134/15625)⟩, ⟨2,2,true,(8491/15625)⟩, ⟨3,10,true,(89233/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(7134/15625)), ((8491/15625),(220/251)), ((23343/55000),(383859/500000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(95837/250000)), ((88279/250000),(585069/1000000)), ((370523/1000000),(220/251)), ((470721/1000000),(204049/250000)), ((89233/125000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,3,false,(383859/500000)⟩, ⟨5,4,true,(151977/250000)⟩, ⟨5,5,false,(204049/250000)⟩, ⟨5,13,true,(879949/1000000)⟩, ⟨6,6,true,(134259/1000000)⟩, ⟨7,6,false,(95837/250000)⟩, ⟨7,7,false,(585069/1000000)⟩, ⟨8,9,false,(204049/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(284631/1000000)), ((31/251),(7134/15625)), ((8491/15625),(220/251)), ((23343/55000),(383859/500000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((478141/1000000),(220/251)), ((13503/25000),(204049/250000)), ((89233/125000),1), ((31/251),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,8,true,(424729/1000000)⟩, ⟨10,9,true,(493387/1000000)⟩, ⟨11,9,true,(13503/25000)⟩, ⟨12,0,false,(284631/1000000)⟩, ⟨12,6,false,(228263/1000000)⟩, ⟨12,7,true,(461527/1000000)⟩, ⟨12,12,true,(210761/500000)⟩, ⟨13,8,true,(478141/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(284631/1000000)), ((31/251),(7134/15625)), ((151977/250000),(427819/500000)), ((23343/55000),(383859/500000)), ((658907/1000000),(427819/500000)), ((76029/125000),(204049/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((478141/1000000),(156699/200000)), ((13503/25000),(204049/250000)), ((211/250),1), ((31/251),(530529/1000000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨14,6,true,(148917/1000000)⟩, ⟨15,8,false,(156699/200000)⟩, ⟨16,2,true,(151977/250000)⟩, ⟨17,10,true,(211/250)⟩, ⟨18,2,false,(427819/500000)⟩, ⟨18,11,false,(530529/1000000)⟩, ⟨19,4,false,(427819/500000)⟩, ⟨20,4,true,(658907/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((130031/1000000),(284631/1000000)), ((70213/500000),(7134/15625)), ((658907/1000000),(427819/500000)), ((108193/250000),(347913/500000)), ((658907/1000000),(427819/500000)), ((84217/125000),(196443/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(573563/1000000)), ((478141/1000000),(156699/200000)), ((13503/25000),(204049/250000)), ((211/250),1), ((31/251),(530529/1000000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨20,5,false,(196443/250000)⟩, ⟨21,1,true,(70213/500000)⟩, ⟨22,5,true,(84217/125000)⟩, ⟨22,7,false,(573563/1000000)⟩, ⟨23,3,true,(108193/250000)⟩, ⟨24,3,false,(347913/500000)⟩, ⟨25,2,true,(658907/1000000)⟩, ⟨26,0,true,(130031/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((130031/1000000),(284631/1000000)), ((2216/15625),(193619/500000)), ((658907/1000000),(208889/250000)), ((108193/250000),(347913/500000)), ((658907/1000000),(427819/500000)), ((84217/125000),(196443/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(573563/1000000)), ((478141/1000000),(156699/200000)), ((13503/25000),(204049/250000)), ((856427/1000000),1), ((65143/500000),(211587/500000)), ((6648/15625),(31657/55000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨27,1,true,(2216/15625)⟩, ⟨0,12,true,(6648/15625)⟩, ⟨28,11,true,(65143/500000)⟩, ⟨1,1,false,(111829/250000)⟩, ⟨2,1,false,(193619/500000)⟩, ⟨3,2,false,(208889/250000)⟩, ⟨3,10,true,(856427/1000000)⟩, ⟨3,11,false,(211587/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((130031/1000000),(284631/1000000)), ((2216/15625),(193619/500000)), ((658907/1000000),(208889/250000)), ((108193/250000),(347913/500000)), ((710517/1000000),(427819/500000)), ((87133/125000),(156761/200000)), ((148917/1000000),(44981/200000)), ((461527/1000000),(532809/1000000)), ((478141/1000000),(156699/200000)), ((13503/25000),(156761/200000)), ((856427/1000000),1), ((65143/500000),(211587/500000)), ((6648/15625),(570593/1000000)), ((944663/1000000),1)]
def cutGroup6 : List Cut := [⟨5,4,true,(710517/1000000)⟩, ⟨5,5,false,(156761/200000)⟩, ⟨5,12,false,(570593/1000000)⟩, ⟨5,13,true,(944663/1000000)⟩, ⟨7,5,true,(87133/125000)⟩, ⟨7,6,false,(44981/200000)⟩, ⟨7,7,false,(532809/1000000)⟩, ⟨8,9,false,(156761/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130031/1000000),(166813/1000000)), ((2216/15625),(193619/500000)), ((658907/1000000),(208889/250000)), ((108193/250000),(172269/250000)), ((710517/1000000),(427819/500000)), ((87133/125000),(156761/200000)), ((148917/1000000),(41989/250000)), ((505627/1000000),(532809/1000000)), ((566367/1000000),(156699/200000)), ((36437/62500),(156761/200000)), ((856427/1000000),1), ((65143/500000),(211587/500000)), ((266043/500000),(570593/1000000)), ((944663/1000000),1)]
def cutGroup7 : List Cut := [⟨10,9,true,(558439/1000000)⟩, ⟨11,3,false,(172269/250000)⟩, ⟨11,9,true,(36437/62500)⟩, ⟨12,0,false,(166813/1000000)⟩, ⟨12,6,false,(41989/250000)⟩, ⟨12,7,true,(505627/1000000)⟩, ⟨12,12,true,(266043/500000)⟩, ⟨13,8,true,(566367/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134057/1000000),(166813/1000000)), ((2216/15625),(76983/500000)), ((710517/1000000),(208889/250000)), ((433477/1000000),(172269/250000)), ((710517/1000000),(208889/250000)), ((87133/125000),(156761/200000)), ((164067/1000000),(41989/250000)), ((511321/1000000),(532809/1000000)), ((566367/1000000),(758297/1000000)), ((36437/62500),(156761/200000)), ((856427/1000000),1), ((65143/500000),(211587/500000)), ((266043/500000),(570593/1000000)), ((944663/1000000),1)]
def cutGroup8 : List Cut := [⟨14,1,false,(76983/500000)⟩, ⟨14,6,true,(164067/1000000)⟩, ⟨14,7,true,(511321/1000000)⟩, ⟨15,8,false,(758297/1000000)⟩, ⟨16,2,true,(710517/1000000)⟩, ⟨16,4,false,(208889/250000)⟩, ⟨29,3,true,(433477/1000000)⟩, ⟨30,0,true,(134057/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨31,11,true,(134057/1000000)⟩, ⟨18,2,false,(832439/1000000)⟩, ⟨18,3,true,(455319/1000000)⟩, ⟨18,11,false,(183907/500000)⟩, ⟨19,4,false,(832439/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor20.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor20 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCFQ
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact coordinate_false p hbox hs hstate29


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmmmp
