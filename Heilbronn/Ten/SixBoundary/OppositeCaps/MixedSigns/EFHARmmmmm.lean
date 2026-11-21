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

/-! The scalar contradiction of the HA/EF route Rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmmmm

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (5,6,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb23 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (5,6,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 5, .hull 6, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht15 (by rfl)
  exact ht23

def seeds : List Endpoint := [⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (774745319/3150050000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (12481837343/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((12481837343/24200000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (774745319/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-774745319/3150050000))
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (1,[45, 356]), (-1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,1,7,9⟩
def clause : Clause := [[(-1,[15, 579]), (-1,[57, 159]), (1,[59, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(-1,[135, 69]), (-1,[159, 36]), (1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 5 1 9
def clause : Clause := [[(1,[15, 469]), (-1,[159, 46]), (-1,[19, 456]), (-1,[59, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (-1,[124, 69]), (1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (4,3,0,9,5) false (1640961/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (5,3,0,1,9) false (3179089/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (4,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (-1,[125, 357]), (1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 6 4 5 1 9
def clause : Clause := [[(-1,[145, 69]), (-1,[159, 46]), (1,[149, 56]), (-1,[459, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (-1,[136, 29]), (-1,[126, 39]), (1,[236, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (4,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,2,4,6,9⟩
def clause : Clause := [[(-1,[24, 69]), (-1,[26, 49]), (1,[29, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,3,6,7,8⟩
def clause : Clause := [[(-1,[346, 478]), (1,[347, 468]), (-1,[348, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 3 0 9 5 false (531/1000) (223/500) (38/125) (1640961/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,3,0) false (531/1000) (3905302593403/13805000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,3,0) false (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 3 0 true
              [(1,[0, 2]), (-1,[2, 3]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,0,9) false (223/500) (49955540787041/251000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,0,9) false (49955540787041/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 0 9 true
              [(-1,[2, 13]), (-1,[0, 12]), (1,[0, 2])] ((-49955540787041/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 3 0 1 9 false (727/1000) (66/125) (66/125) (3179089/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (5,3,0) false (727/1000) (529671/1000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,3,0) false (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 3 0 true
              [(1,[0, 2]), (-1,[2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (4,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 25, 21], ⟨347, false, (284329/1000000)⟩⟩, ⟨.polynomial 1, [2, 22, 20], ⟨157, false, (372179/1000000)⟩⟩, ⟨.polynomial 2, [48, 40, 47, 42, 13], ⟨39, true, (32903/125000)⟩⟩, ⟨.polynomial 3, [48, 40, 0, 42, 13], ⟨36, true, (2327/20000)⟩⟩, ⟨.polynomial 4, [40, 31, 39, 32, 7], ⟨234, true, (48577/500000)⟩⟩, ⟨.polynomial 5, [34, 24, 33, 26, 6], ⟨347, true, (60049/500000)⟩⟩, ⟨.polynomial 6, [34, 24, 33, 25, 5], ⟨148, true, (43733/250000)⟩⟩, ⟨.polynomial 7, [53, 29, 48, 36, 20], ⟨356, true, (10071/40000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (10071/40000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, true, (60049/500000)⟩, ⟨234, true, (48577/500000)⟩, ⟨36, true, (2327/20000)⟩, ⟨39, true, (32903/125000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 29, 52, 33, 14], ⟨57, true, (159901/1000000)⟩⟩, ⟨.polynomial 9, [51, 25, 0, 26, 7], ⟨59, true, (13709/125000)⟩⟩, ⟨.polynomial 10, [42, 26, 41, 27, 8], ⟨259, true, (27869/250000)⟩⟩, ⟨.polynomial 11, [37, 32, 36, 34, 17], ⟨157, true, (159901/1000000)⟩⟩, ⟨.polynomial 12, [38, 28, 37, 29, 10], ⟨359, true, (19449/125000)⟩⟩, ⟨.polynomial 13, [58, 30, 51, 39, 24], ⟨139, true, (32903/125000)⟩⟩, ⟨.polynomial 14, [57, 31, 52, 37, 25], ⟨149, true, (157257/1000000)⟩⟩, ⟨.polynomial 15, [49, 39, 45, 43, 24], ⟨146, true, (130489/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (130489/1000000)⟩, ⟨149, true, (157257/1000000)⟩, ⟨139, true, (32903/125000)⟩, ⟨359, true, (19449/125000)⟩, ⟨157, true, (159901/1000000)⟩, ⟨259, true, (27869/250000)⟩, ⟨59, true, (13709/125000)⟩, ⟨57, true, (159901/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 40, 46, 42, 25], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 17, [53, 58, 41, 67, 47, 63, 28], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 18, [52, 55, 3, 66, 51, 57, 25], ⟨46, true, (71693/500000)⟩⟩, ⟨.polynomial 19, [45, 56, 36, 15, 6, 58, 21], ⟨56, true, (108043/1000000)⟩⟩, ⟨.polynomial 20, [66, 50, 12, 69, 0, 56, 28], ⟨36, true, (49/400)⟩⟩, ⟨.polynomial 21, [71, 45, 1, 57, 69, 47, 35], ⟨256, true, (72391/500000)⟩⟩, ⟨.polynomial 22, [39, 3, 60, 44, 12, 6, 33], ⟨469, true, (159831/1000000)⟩⟩, ⟨.polynomial 23, [69, 42, 65, 17, 68, 44, 28], ⟨47, true, (1938/15625)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (1938/15625)⟩, ⟨469, true, (159831/1000000)⟩, ⟨256, true, (72391/500000)⟩, ⟨36, true, (49/400)⟩, ⟨56, true, (108043/1000000)⟩, ⟨46, true, (71693/500000)⟩, ⟨236, true, (69211/500000)⟩, ⟨156, true, (24879/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 39, 58, 61, 73, 1, 36], ⟨269, true, (99389/1000000)⟩⟩, ⟨.polynomial 25, [1, 16, 46], ⟨45, true, (376933/1000000)⟩⟩, ⟨.polynomial 26, [6, 65, 9], ⟨15, true, (162719/500000)⟩⟩, ⟨.polynomial 27, [9, 57, 51], ⟨123, true, (162211/500000)⟩⟩, ⟨.polynomial 28, [6, 58, 11], ⟨125, true, (362177/1000000)⟩⟩, ⟨.polynomial 29, [59, 4, 44], ⟨129, true, (285389/1000000)⟩⟩, ⟨.polynomial 30, [24, 55, 51], ⟨345, true, (153049/500000)⟩⟩, ⟨.polynomial 31, [52, 50, 19], ⟨145, true, (345901/1000000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (345901/1000000)⟩, ⟨345, true, (153049/500000)⟩, ⟨129, true, (285389/1000000)⟩, ⟨125, true, (362177/1000000)⟩, ⟨123, true, (162211/500000)⟩, ⟨15, true, (162719/500000)⟩, ⟨45, true, (376933/1000000)⟩, ⟨269, true, (99389/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨145, true, (345901/1000000)⟩, ⟨345, true, (153049/500000)⟩, ⟨129, true, (285389/1000000)⟩, ⟨125, true, (362177/1000000)⟩, ⟨123, true, (162211/500000)⟩, ⟨15, true, (162719/500000)⟩, ⟨45, true, (376933/1000000)⟩, ⟨36, true, (49/400)⟩, ⟨56, true, (108043/1000000)⟩, ⟨139, true, (32903/125000)⟩, ⟨359, true, (19449/125000)⟩, ⟨259, true, (27869/250000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, true, (60049/500000)⟩, ⟨234, true, (48577/500000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 11, 12, 18, 19, 21, 25, 26, 27, 30, 31, 32, 33, 36, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 62, 66, 67, 69, 70, 71, 78, 79, 80, 81, 82, 83, 84] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 21], ⟨239, true, (2217/15625)⟩⟩, ⟨.polynomial 33, [6], ⟨13, true, (162719/500000)⟩⟩, ⟨.polynomial 34, [2], ⟨134, false, (654099/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨135, false, (346951/500000)⟩⟩, ⟨.polynomial 36, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [33, 41, 51, 14, 13, 8, 7], ⟨456, true, (323467/1000000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (323467/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (346951/500000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (162719/500000)⟩, ⟨239, true, (2217/15625)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [31, 35, 50, 52, 59, 12, 7], ⟨236, true, (38287/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [32, 36, 51, 53, 58, 12, 20], ⟨256, true, (22327/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,4, true⟩, [32, 44, 49, 1, 60, 56, 35], ⟨46, false, (478277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [33, 45, 50, 2, 14, 47], ⟨156, true, (125671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [34, 46, 51, 3, 23, 22, 41], ⟨569, true, (104423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [33, 46, 48, 26, 49, 13], ⟨157, true, (17313/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [32, 0, 45, 47, 15, 52], ⟨347, true, (124613/1000000)⟩⟩, ⟨.polynomial 39, [16, 9], ⟨349, true, (5193/20000)⟩⟩]
def state5 : List Endpoint := [⟨349, true, (5193/20000)⟩, ⟨347, true, (124613/1000000)⟩, ⟨157, true, (17313/100000)⟩, ⟨569, true, (104423/1000000)⟩, ⟨156, true, (125671/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨256, true, (22327/125000)⟩, ⟨236, true, (38287/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 40, [12, 9], ⟨359, false, (752871/1000000)⟩⟩, ⟨.polynomial 41, [62, 0], ⟨39, true, (31407/100000)⟩⟩, ⟨.polynomial 42, [24, 12], ⟨49, true, (81547/250000)⟩⟩, ⟨.polynomial 43, [27, 63, 7], ⟨15, true, (163357/500000)⟩⟩, ⟨.polynomial 44, [11, 59, 54], ⟨123, true, (84787/250000)⟩⟩, ⟨.polynomial 45, [11, 60, 9], ⟨125, true, (397287/1000000)⟩⟩, ⟨.polynomial 0, [7, 57, 55], ⟨345, true, (310613/1000000)⟩⟩, ⟨.polynomial 1, [56, 54, 9], ⟨145, true, (35913/100000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (35913/100000)⟩, ⟨345, true, (310613/1000000)⟩, ⟨125, true, (397287/1000000)⟩, ⟨123, true, (84787/250000)⟩, ⟨15, true, (163357/500000)⟩, ⟨49, true, (81547/250000)⟩, ⟨39, true, (31407/100000)⟩, ⟨359, false, (752871/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 46, [74, 67, 72, 5, 49], ⟨29, true, (99819/1000000)⟩⟩, ⟨.polynomial 3, [23, 67, 7, 69, 48], ⟨36, true, (5489/40000)⟩⟩, ⟨.polynomial 47, [40, 62, 5, 3, 23], ⟨235, true, (59931/250000)⟩⟩, ⟨.polynomial 48, [0, 64, 68, 4, 46], ⟨234, true, (5441/50000)⟩⟩, ⟨.polynomial 49, [0, 37, 7, 12, 25], ⟨239, true, (178419/1000000)⟩⟩, ⟨.polynomial 5, [6, 60, 67, 62, 47], ⟨347, true, (25073/200000)⟩⟩, ⟨.polynomial 50, [75, 6, 10, 7, 26], ⟨45, true, (420379/1000000)⟩⟩, ⟨.polynomial 8, [76, 64, 0, 66, 51], ⟨57, true, (187857/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (187857/1000000)⟩, ⟨45, true, (420379/1000000)⟩, ⟨347, true, (25073/200000)⟩, ⟨239, true, (178419/1000000)⟩, ⟨234, true, (5441/50000)⟩, ⟨235, true, (59931/250000)⟩, ⟨36, true, (5489/40000)⟩, ⟨29, true, (99819/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 51, [5, 18, 10, 67, 28], ⟨257, true, (113057/1000000)⟩⟩, ⟨.polynomial 10, [11, 61, 0, 62, 48], ⟨259, true, (31881/250000)⟩⟩, ⟨.polynomial 11, [70, 67, 69, 10, 54], ⟨157, true, (87873/500000)⟩⟩, ⟨.polynomial 52, [33, 11, 15, 73, 31], ⟨14, true, (47057/125000)⟩⟩, ⟨.polynomial 13, [34, 65, 79, 72, 60], ⟨139, true, (269767/1000000)⟩⟩, ⟨.polynomial 14, [1, 66, 80, 13, 61], ⟨149, true, (204863/1000000)⟩⟩, ⟨.polynomial 16, [16, 72, 77, 74, 60], ⟨156, true, (65309/500000)⟩⟩, ⟨.polynomial 53, [77, 0, 73, 15, 35], ⟨146, true, (131299/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (131299/1000000)⟩, ⟨156, true, (65309/500000)⟩, ⟨149, true, (204863/1000000)⟩, ⟨139, true, (269767/1000000)⟩, ⟨14, true, (47057/125000)⟩, ⟨157, true, (87873/500000)⟩, ⟨259, true, (31881/250000)⟩, ⟨257, true, (113057/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [17, 84, 16, 14, 78, 48, 36], ⟨46, true, (181443/1000000)⟩⟩, ⟨.polynomial 55, [17, 83, 70, 0, 73, 85, 58], ⟨56, true, (114239/1000000)⟩⟩, ⟨.polynomial 56, [21, 84, 76, 17, 81, 24, 65], ⟨236, true, (80793/500000)⟩⟩, ⟨.polynomial 57, [83, 53, 5, 16, 45, 20, 39], ⟨249, true, (307099/1000000)⟩⟩, ⟨.polynomial 58, [36, 7, 31, 82, 76, 78, 40], ⟨469, true, (102353/500000)⟩⟩, ⟨.polynomial 23, [90, 76, 25, 15, 43, 78, 41], ⟨47, true, (2713/15625)⟩⟩, ⟨.polynomial 59, [18, 11, 86, 81, 25, 79, 43], ⟨257, true, (29261/200000)⟩⟩, ⟨.polynomial 24, [97, 74, 87, 89, 95, 2, 72], ⟨269, true, (26233/250000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (26233/250000)⟩, ⟨257, true, (29261/200000)⟩, ⟨47, true, (2713/15625)⟩, ⟨469, true, (102353/500000)⟩, ⟨249, true, (307099/1000000)⟩, ⟨236, true, (80793/500000)⟩, ⟨56, true, (114239/1000000)⟩, ⟨46, true, (181443/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨269, true, (26233/250000)⟩, ⟨257, true, (29261/200000)⟩, ⟨47, true, (2713/15625)⟩, ⟨249, true, (307099/1000000)⟩, ⟨236, true, (80793/500000)⟩, ⟨56, true, (114239/1000000)⟩, ⟨146, true, (131299/1000000)⟩, ⟨156, true, (65309/500000)⟩, ⟨139, true, (269767/1000000)⟩, ⟨157, true, (87873/500000)⟩, ⟨259, true, (31881/250000)⟩, ⟨57, true, (187857/1000000)⟩, ⟨347, true, (25073/200000)⟩, ⟨239, true, (178419/1000000)⟩, ⟨234, true, (5441/50000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨256, true, (22327/125000)⟩, ⟨456, true, (323467/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (346951/500000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 4, 5, 6, 8, 9, 11, 13, 14, 16, 18, 19, 20, 37, 38, 40, 41, 42, 43, 44, 60, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [2, 11, 40], ⟨45, true, (454489/1000000)⟩⟩, ⟨.polynomial 26, [6, 52, 8], ⟨15, true, (337857/1000000)⟩⟩, ⟨.polynomial 27, [6, 48, 43], ⟨123, true, (173793/500000)⟩⟩, ⟨.polynomial 28, [19, 49, 10], ⟨125, true, (201117/500000)⟩⟩, ⟨.polynomial 29, [50, 4, 38], ⟨129, true, (72733/250000)⟩⟩, ⟨.polynomial 30, [17, 47, 45], ⟨345, true, (62273/200000)⟩⟩, ⟨.polynomial 60, [27, 14, 24], ⟨359, false, (134627/200000)⟩⟩, ⟨.polynomial 31, [47, 45, 16], ⟨145, true, (180873/500000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (180873/500000)⟩, ⟨359, false, (134627/200000)⟩, ⟨345, true, (62273/200000)⟩, ⟨129, true, (72733/250000)⟩, ⟨125, true, (201117/500000)⟩, ⟨123, true, (173793/500000)⟩, ⟨15, true, (337857/1000000)⟩, ⟨45, true, (454489/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [28], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 62, [26, 28], ⟨469, true, (122367/500000)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (337857/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨134, false, (319127/500000)⟩⟩, ⟨.polynomial 35, [6], ⟨135, false, (137727/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [43, 47, 62, 64, 71, 10, 26], ⟨236, true, (82979/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [44, 48, 63, 65, 71, 61, 17], ⟨246, true, (130759/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [45, 49, 64, 66, 71, 11, 25], ⟨256, true, (196373/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (196373/1000000)⟩, ⟨246, true, (130759/500000)⟩, ⟨236, true, (82979/500000)⟩, ⟨135, false, (137727/200000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (337857/1000000)⟩, ⟨469, true, (122367/500000)⟩, ⟨358, true, (1/5)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [45, 57, 62, 2, 12, 59], ⟨156, true, (26263/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [45, 57, 59, 29, 69, 16], ⟨57, true, (194601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [46, 58, 60, 30, 61, 10], ⟨157, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [45, 0, 57, 59, 13, 64], ⟨347, true, (12549/100000)⟩⟩, ⟨.polynomial 39, [14, 39], ⟨349, true, (132059/500000)⟩⟩, ⟨.polynomial 41, [73, 14], ⟨39, true, (42113/125000)⟩⟩, ⟨.polynomial 42, [21, 41], ⟨49, true, (49163/125000)⟩⟩, ⟨.polynomial 63, [25, 5, 63], ⟨45, true, (461233/1000000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (461233/1000000)⟩, ⟨49, true, (49163/125000)⟩, ⟨39, true, (42113/125000)⟩, ⟨349, true, (132059/500000)⟩, ⟨347, true, (12549/100000)⟩, ⟨157, true, (176263/1000000)⟩, ⟨57, true, (194601/1000000)⟩, ⟨156, true, (26263/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 43, [29, 75, 7], ⟨15, true, (169277/500000)⟩⟩, ⟨.polynomial 44, [11, 71, 66], ⟨123, true, (175979/500000)⟩⟩, ⟨.polynomial 64, [11, 72, 32], ⟨124, true, (485817/1000000)⟩⟩, ⟨.polynomial 45, [11, 73, 10], ⟨125, true, (26293/62500)⟩⟩, ⟨.polynomial 0, [8, 70, 68], ⟨345, true, (31149/100000)⟩⟩, ⟨.polynomial 1, [69, 67, 10], ⟨145, true, (362263/1000000)⟩⟩, ⟨.polynomial 46, [87, 80, 85, 7, 62], ⟨29, true, (27027/250000)⟩⟩, ⟨.polynomial 3, [20, 80, 9, 82, 61], ⟨36, true, (144789/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (144789/1000000)⟩, ⟨29, true, (27027/250000)⟩, ⟨145, true, (362263/1000000)⟩, ⟨345, true, (31149/100000)⟩, ⟨125, true, (26293/62500)⟩, ⟨124, true, (485817/1000000)⟩, ⟨123, true, (175979/500000)⟩, ⟨15, true, (169277/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [46, 75, 6, 3, 20], ⟨235, true, (131037/500000)⟩⟩, ⟨.polynomial 48, [0, 77, 81, 4, 60], ⟨234, true, (113413/1000000)⟩⟩, ⟨.polynomial 49, [0, 42, 8, 13, 22], ⟨239, true, (9679/50000)⟩⟩, ⟨.polynomial 5, [6, 73, 80, 75, 61], ⟨347, true, (125511/1000000)⟩⟩, ⟨.polynomial 8, [88, 76, 12, 78, 64], ⟨57, true, (39187/200000)⟩⟩, ⟨.polynomial 10, [9, 72, 38, 73, 60], ⟨259, true, (1771/12500)⟩⟩, ⟨.polynomial 11, [81, 78, 80, 8, 66], ⟨157, true, (35273/200000)⟩⟩, ⟨.polynomial 13, [28, 75, 89, 82, 70], ⟨139, true, (271517/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (271517/1000000)⟩, ⟨157, true, (35273/200000)⟩, ⟨259, true, (1771/12500)⟩, ⟨57, true, (39187/200000)⟩, ⟨347, true, (125511/1000000)⟩, ⟨239, true, (9679/50000)⟩, ⟨234, true, (113413/1000000)⟩, ⟨235, true, (131037/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨139, true, (271517/1000000)⟩, ⟨157, true, (35273/200000)⟩, ⟨259, true, (1771/12500)⟩, ⟨57, true, (39187/200000)⟩, ⟨347, true, (125511/1000000)⟩, ⟨239, true, (9679/50000)⟩, ⟨234, true, (113413/1000000)⟩, ⟨36, true, (144789/1000000)⟩, ⟨29, true, (27027/250000)⟩, ⟨145, true, (362263/1000000)⟩, ⟨345, true, (31149/100000)⟩, ⟨125, true, (26293/62500)⟩, ⟨124, true, (485817/1000000)⟩, ⟨123, true, (175979/500000)⟩, ⟨15, true, (169277/500000)⟩, ⟨39, true, (42113/125000)⟩, ⟨256, true, (196373/1000000)⟩, ⟨246, true, (130759/500000)⟩, ⟨135, false, (137727/200000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (337857/1000000)⟩, ⟨469, true, (122367/500000)⟩, ⟨358, true, (1/5)⟩, ⟨129, true, (72733/250000)⟩, ⟨56, true, (114239/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 24, 25, 27, 28, 29, 30, 31, 35, 45, 55, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [11, 48, 53, 50, 36], ⟨156, true, (33479/250000)⟩⟩, ⟨.polynomial 53, [53, 0, 49, 10, 19], ⟨146, true, (67421/500000)⟩⟩, ⟨.polynomial 54, [12, 59, 11, 9, 54, 26, 20], ⟨46, true, (23941/125000)⟩⟩, ⟨.polynomial 55, [12, 58, 46, 0, 49, 60, 35], ⟨56, true, (58311/500000)⟩⟩, ⟨.polynomial 56, [17, 59, 52, 12, 57, 19, 41], ⟨236, true, (171013/1000000)⟩⟩, ⟨.polynomial 65, [15, 28, 14, 10, 57, 7, 23], ⟨249, true, (81083/250000)⟩⟩, ⟨.polynomial 23, [64, 51, 20, 10, 26, 53, 24], ⟨47, true, (11179/62500)⟩⟩, ⟨.polynomial 59, [13, 8, 19, 56, 20, 54, 26], ⟨257, true, (15341/100000)⟩⟩]
def state15 : List Endpoint := [⟨257, true, (15341/100000)⟩, ⟨47, true, (11179/62500)⟩, ⟨249, true, (81083/250000)⟩, ⟨236, true, (171013/1000000)⟩, ⟨56, true, (58311/500000)⟩, ⟨46, true, (23941/125000)⟩, ⟨146, true, (67421/500000)⟩, ⟨156, true, (33479/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [71, 49, 20, 63, 69, 29, 47], ⟨269, true, (13759/125000)⟩⟩, ⟨.polynomial 25, [2, 12, 56], ⟨45, true, (467799/1000000)⟩⟩, ⟨.polynomial 26, [6, 67, 9], ⟨15, true, (171769/500000)⟩⟩, ⟨.polynomial 27, [6, 64, 59], ⟨123, true, (357013/1000000)⟩⟩, ⟨.polynomial 66, [29, 65, 10], ⟨124, true, (6117/12500)⟩⟩, ⟨.polynomial 28, [29, 66, 12], ⟨125, true, (423289/1000000)⟩⟩, ⟨.polynomial 29, [67, 5, 55], ⟨129, true, (37009/125000)⟩⟩, ⟨.polynomial 30, [19, 64, 62], ⟨345, true, (311511/1000000)⟩⟩]
def state16 : List Endpoint := [⟨345, true, (311511/1000000)⟩, ⟨129, true, (37009/125000)⟩, ⟨125, true, (423289/1000000)⟩, ⟨124, true, (6117/12500)⟩, ⟨123, true, (357013/1000000)⟩, ⟨15, true, (171769/500000)⟩, ⟨45, true, (467799/1000000)⟩, ⟨269, true, (13759/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 60, [34, 16, 42], ⟨359, false, (333059/500000)⟩⟩, ⟨.polynomial 31, [64, 62, 18], ⟨145, true, (72473/200000)⟩⟩, ⟨.polynomial 33, [7], ⟨13, true, (171769/500000)⟩⟩, ⟨.polynomial 34, [1], ⟨134, false, (127527/200000)⟩⟩, ⟨.polynomial 35, [4], ⟨135, false, (688489/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [58, 62, 76, 78, 85, 9, 26], ⟨236, true, (85617/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [59, 63, 77, 79, 85, 9, 16], ⟨246, true, (133159/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [60, 64, 78, 80, 85, 9, 25], ⟨256, true, (208971/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (208971/1000000)⟩, ⟨246, true, (133159/500000)⟩, ⟨236, true, (85617/500000)⟩, ⟨135, false, (688489/1000000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (171769/500000)⟩, ⟨145, true, (72473/200000)⟩, ⟨359, false, (333059/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨256, true, (208971/1000000)⟩, ⟨246, true, (133159/500000)⟩, ⟨236, true, (85617/500000)⟩, ⟨135, false, (688489/1000000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (171769/500000)⟩, ⟨145, true, (72473/200000)⟩, ⟨359, false, (333059/500000)⟩, ⟨345, true, (311511/1000000)⟩, ⟨129, true, (37009/125000)⟩, ⟨125, true, (423289/1000000)⟩, ⟨45, true, (467799/1000000)⟩, ⟨257, true, (15341/100000)⟩, ⟨47, true, (11179/62500)⟩, ⟨56, true, (58311/500000)⟩, ⟨146, true, (67421/500000)⟩, ⟨139, true, (271517/1000000)⟩, ⟨347, true, (125511/1000000)⟩, ⟨234, true, (113413/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 20, 22, 24, 28, 30, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [31, 42, 47, 2, 10, 44], ⟨156, true, (67141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [31, 42, 44, 18, 53, 12], ⟨57, true, (197233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [32, 43, 45, 19, 46, 8], ⟨157, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [31, 0, 42, 44, 11, 49], ⟨347, true, (25103/200000)⟩⟩, ⟨.polynomial 39, [12, 26], ⟨349, true, (132121/500000)⟩⟩, ⟨.polynomial 41, [57, 12], ⟨39, true, (169457/500000)⟩⟩, ⟨.polynomial 42, [17, 28], ⟨49, true, (202411/500000)⟩⟩, ⟨.polynomial 63, [20, 5, 48], ⟨45, true, (469097/1000000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (469097/1000000)⟩, ⟨49, true, (202411/500000)⟩, ⟨39, true, (169457/500000)⟩, ⟨349, true, (132121/500000)⟩, ⟨347, true, (25103/200000)⟩, ⟨157, true, (35277/200000)⟩, ⟨57, true, (197233/1000000)⟩, ⟨156, true, (67141/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [22, 59, 7], ⟨15, true, (10747/31250)⟩⟩, ⟨.polynomial 44, [11, 56, 51], ⟨123, true, (178617/500000)⟩⟩, ⟨.polynomial 64, [11, 57, 25], ⟨124, true, (6177/12500)⟩⟩, ⟨.polynomial 45, [11, 58, 10], ⟨125, true, (436253/1000000)⟩⟩, ⟨.polynomial 0, [8, 55, 53], ⟨345, true, (62303/200000)⟩⟩, ⟨.polynomial 1, [54, 52, 10], ⟨145, true, (72477/200000)⟩⟩, ⟨.polynomial 67, [70, 63, 68, 7, 34], ⟨29, true, (54979/500000)⟩⟩, ⟨.polynomial 3, [20, 64, 9, 66, 47], ⟨36, true, (3661/25000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (3661/25000)⟩, ⟨29, true, (54979/500000)⟩, ⟨145, true, (72477/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨125, true, (436253/1000000)⟩, ⟨124, true, (6177/12500)⟩, ⟨123, true, (178617/500000)⟩, ⟨15, true, (10747/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [34, 60, 6, 3, 20], ⟨235, true, (53747/200000)⟩⟩, ⟨.polynomial 48, [0, 62, 65, 4, 46], ⟨234, true, (22947/200000)⟩⟩, ⟨.polynomial 49, [0, 34, 8, 13, 22], ⟨239, true, (196897/1000000)⟩⟩, ⟨.polynomial 8, [71, 60, 11, 62, 49], ⟨57, true, (19749/100000)⟩⟩, ⟨.polynomial 10, [8, 56, 32, 57, 45], ⟨259, true, (9209/62500)⟩⟩, ⟨.polynomial 11, [65, 62, 64, 7, 51], ⟨157, true, (176389/1000000)⟩⟩, ⟨.polynomial 13, [27, 59, 72, 66, 55], ⟨139, true, (136159/500000)⟩⟩, ⟨.polynomial 16, [11, 65, 70, 67, 54], ⟨156, true, (136109/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (136109/1000000)⟩, ⟨139, true, (136159/500000)⟩, ⟨157, true, (176389/1000000)⟩, ⟨259, true, (9209/62500)⟩, ⟨57, true, (19749/100000)⟩, ⟨239, true, (196897/1000000)⟩, ⟨234, true, (22947/200000)⟩, ⟨235, true, (53747/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [70, 0, 66, 10, 27], ⟨146, true, (27259/200000)⟩⟩, ⟨.polynomial 54, [12, 76, 11, 9, 71, 39, 28], ⟨46, true, (48499/250000)⟩⟩, ⟨.polynomial 55, [12, 75, 63, 0, 66, 77, 53], ⟨56, true, (117089/1000000)⟩⟩, ⟨.polynomial 56, [17, 76, 69, 12, 74, 21, 59], ⟨236, true, (172973/1000000)⟩⟩, ⟨.polynomial 68, [15, 75, 14, 0, 74, 28, 31], ⟨246, true, (10689/40000)⟩⟩, ⟨.polynomial 65, [16, 38, 15, 10, 75, 8, 32], ⟨249, true, (41519/125000)⟩⟩, ⟨.polynomial 23, [82, 69, 21, 26, 35, 71, 33], ⟨47, true, (180647/1000000)⟩⟩, ⟨.polynomial 59, [13, 9, 20, 74, 21, 72, 35], ⟨257, true, (38979/250000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (38979/250000)⟩, ⟨47, true, (180647/1000000)⟩, ⟨249, true, (41519/125000)⟩, ⟨246, true, (10689/40000)⟩, ⟨236, true, (172973/1000000)⟩, ⟨56, true, (117089/1000000)⟩, ⟨46, true, (48499/250000)⟩, ⟨146, true, (27259/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨257, true, (38979/250000)⟩, ⟨47, true, (180647/1000000)⟩, ⟨249, true, (41519/125000)⟩, ⟨246, true, (10689/40000)⟩, ⟨236, true, (172973/1000000)⟩, ⟨56, true, (117089/1000000)⟩, ⟨146, true, (27259/200000)⟩, ⟨156, true, (136109/1000000)⟩, ⟨139, true, (136159/500000)⟩, ⟨157, true, (176389/1000000)⟩, ⟨259, true, (9209/62500)⟩, ⟨57, true, (19749/100000)⟩, ⟨234, true, (22947/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨256, true, (208971/1000000)⟩, ⟨135, false, (688489/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 19, 28, 32, 35, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [1, 11, 38], ⟨45, true, (471137/1000000)⟩⟩, ⟨.polynomial 26, [6, 49, 8], ⟨15, true, (173099/500000)⟩⟩, ⟨.polynomial 27, [6, 46, 41], ⟨123, true, (358973/1000000)⟩⟩, ⟨.polynomial 66, [6, 47, 9], ⟨124, true, (12413/25000)⟩⟩, ⟨.polynomial 28, [19, 48, 11], ⟨125, true, (1369/3125)⟩⟩, ⟨.polynomial 60, [21, 13, 24], ⟨359, false, (665171/1000000)⟩⟩, ⟨.polynomial 31, [44, 42, 15], ⟨145, true, (362389/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨13, true, (173099/500000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (173099/500000)⟩, ⟨145, true, (362389/1000000)⟩, ⟨359, false, (665171/1000000)⟩, ⟨125, true, (1369/3125)⟩, ⟨124, true, (12413/25000)⟩, ⟨123, true, (358973/1000000)⟩, ⟨15, true, (173099/500000)⟩, ⟨45, true, (471137/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [1], ⟨134, false, (637611/1000000)⟩⟩, ⟨.polynomial 35, [22], ⟨135, false, (137697/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [39, 42, 56, 58, 63, 6, 12], ⟨246, true, (269533/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [40, 43, 57, 59, 63, 6, 21], ⟨256, true, (107689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [40, 51, 56, 16, 7, 53], ⟨156, true, (136367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [40, 51, 53, 27, 62, 12], ⟨57, true, (197893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [41, 52, 54, 28, 55, 7], ⟨157, true, (17639/100000)⟩⟩, ⟨.polynomial 41, [64, 9], ⟨39, true, (67837/200000)⟩⟩]
def state23 : List Endpoint := [⟨39, true, (67837/200000)⟩, ⟨157, true, (17639/100000)⟩, ⟨57, true, (197893/1000000)⟩, ⟨156, true, (136367/1000000)⟩, ⟨256, true, (107689/500000)⟩, ⟨246, true, (269533/1000000)⟩, ⟨135, false, (137697/200000)⟩, ⟨134, false, (637611/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [15, 36], ⟨49, true, (40771/100000)⟩⟩, ⟨.polynomial 63, [18, 3, 55], ⟨45, true, (23577/50000)⟩⟩, ⟨.polynomial 43, [23, 66, 5], ⟨15, true, (43307/125000)⟩⟩, ⟨.polynomial 64, [8, 63, 25], ⟨124, true, (124707/250000)⟩⟩, ⟨.polynomial 45, [8, 64, 7], ⟨125, true, (88949/200000)⟩⟩, ⟨.polynomial 1, [59, 57, 6], ⟨145, true, (36239/100000)⟩⟩, ⟨.polynomial 67, [75, 68, 73, 5, 40], ⟨29, true, (2763/25000)⟩⟩, ⟨.polynomial 3, [15, 69, 7, 71, 52], ⟨36, true, (36767/250000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (36767/250000)⟩, ⟨29, true, (2763/25000)⟩, ⟨145, true, (36239/100000)⟩, ⟨125, true, (88949/200000)⟩, ⟨124, true, (124707/250000)⟩, ⟨15, true, (43307/125000)⟩, ⟨45, true, (23577/50000)⟩, ⟨49, true, (40771/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [36, 65, 21, 37, 15], ⟨235, true, (270693/1000000)⟩⟩, ⟨.polynomial 48, [0, 67, 70, 38, 51], ⟨234, true, (57561/500000)⟩⟩, ⟨.polynomial 8, [75, 64, 8, 66, 53], ⟨57, true, (197973/1000000)⟩⟩, ⟨.polynomial 10, [6, 60, 27, 61, 50], ⟨259, true, (150093/1000000)⟩⟩, ⟨.polynomial 13, [20, 62, 75, 69, 58], ⟨139, true, (272693/1000000)⟩⟩, ⟨.polynomial 16, [8, 68, 73, 70, 57], ⟨156, true, (68653/500000)⟩⟩, ⟨.polynomial 53, [73, 0, 69, 8, 20], ⟨146, true, (17133/125000)⟩⟩, ⟨.polynomial 54, [44, 79, 9, 7, 74, 36, 21], ⟨46, true, (194629/1000000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (194629/1000000)⟩, ⟨146, true, (17133/125000)⟩, ⟨156, true, (68653/500000)⟩, ⟨139, true, (272693/1000000)⟩, ⟨259, true, (150093/1000000)⟩, ⟨57, true, (197973/1000000)⟩, ⟨234, true, (57561/500000)⟩, ⟨235, true, (270693/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [10, 78, 66, 0, 69, 80, 57], ⟨56, true, (29301/250000)⟩⟩, ⟨.polynomial 56, [30, 79, 72, 10, 77, 17, 62], ⟨236, true, (6941/40000)⟩⟩, ⟨.polynomial 68, [47, 78, 12, 0, 77, 22, 24], ⟨246, true, (271629/1000000)⟩⟩, ⟨.polynomial 23, [84, 71, 16, 49, 27, 73, 25], ⟨47, true, (5671/31250)⟩⟩, ⟨.polynomial 59, [10, 21, 16, 76, 33, 74, 27], ⟨257, true, (156963/1000000)⟩⟩, ⟨.polynomial 25, [1, 10, 75], ⟨45, true, (94489/200000)⟩⟩, ⟨.polynomial 26, [5, 86, 8], ⟨15, true, (34751/100000)⟩⟩, ⟨.polynomial 27, [5, 83, 78], ⟨123, true, (14381/40000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (14381/40000)⟩, ⟨15, true, (34751/100000)⟩, ⟨45, true, (94489/200000)⟩, ⟨257, true, (156963/1000000)⟩, ⟨47, true, (5671/31250)⟩, ⟨246, true, (271629/1000000)⟩, ⟨236, true, (6941/40000)⟩, ⟨56, true, (29301/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨123, true, (14381/40000)⟩, ⟨15, true, (34751/100000)⟩, ⟨45, true, (94489/200000)⟩, ⟨257, true, (156963/1000000)⟩, ⟨47, true, (5671/31250)⟩, ⟨246, true, (271629/1000000)⟩, ⟨236, true, (6941/40000)⟩, ⟨56, true, (29301/250000)⟩, ⟨146, true, (17133/125000)⟩, ⟨156, true, (68653/500000)⟩, ⟨139, true, (272693/1000000)⟩, ⟨259, true, (150093/1000000)⟩, ⟨234, true, (57561/500000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨256, true, (107689/500000)⟩, ⟨135, false, (137697/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 18, 25, 28, 30, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [5, 46, 8], ⟨124, true, (501693/1000000)⟩⟩, ⟨.polynomial 28, [16, 47, 10], ⟨125, true, (111421/250000)⟩⟩, ⟨.polynomial 60, [18, 12, 23], ⟨359, false, (83099/125000)⟩⟩, ⟨.polynomial 33, [4], ⟨13, true, (34751/100000)⟩⟩, ⟨.polynomial 34, [17], ⟨134, false, (63761/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [36, 39, 53, 55, 59, 3, 16], ⟨256, true, (218579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [36, 47, 52, 12, 4, 49], ⟨156, true, (68719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [36, 47, 49, 25, 58, 9], ⟨57, true, (24769/125000)⟩⟩]
def state27 : List Endpoint := [⟨57, true, (24769/125000)⟩, ⟨156, true, (68719/500000)⟩, ⟨256, true, (218579/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (34751/100000)⟩, ⟨359, false, (83099/125000)⟩, ⟨125, true, (111421/250000)⟩, ⟨124, true, (501693/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [59, 5], ⟨39, true, (169647/500000)⟩⟩, ⟨.polynomial 42, [11, 31], ⟨49, true, (204421/500000)⟩⟩, ⟨.polynomial 63, [14, 2, 50], ⟨45, true, (29539/62500)⟩⟩, ⟨.polynomial 43, [18, 61, 4], ⟨15, true, (173821/500000)⟩⟩, ⟨.polynomial 45, [6, 58, 5], ⟨125, true, (449017/1000000)⟩⟩, ⟨.polynomial 67, [68, 61, 66, 3, 33], ⟨29, true, (5537/50000)⟩⟩, ⟨.polynomial 3, [10, 62, 5, 64, 45], ⟨36, true, (147373/1000000)⟩⟩, ⟨.polynomial 47, [27, 58, 15, 32, 10], ⟨235, true, (54257/200000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (54257/200000)⟩, ⟨36, true, (147373/1000000)⟩, ⟨29, true, (5537/50000)⟩, ⟨125, true, (449017/1000000)⟩, ⟨15, true, (173821/500000)⟩, ⟨45, true, (29539/62500)⟩, ⟨49, true, (204421/500000)⟩, ⟨39, true, (169647/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [0, 60, 63, 33, 44], ⟨234, true, (115239/1000000)⟩⟩, ⟨.polynomial 8, [68, 57, 6, 59, 46], ⟨57, true, (198187/1000000)⟩⟩, ⟨.polynomial 10, [5, 53, 21, 54, 43], ⟨259, true, (75711/500000)⟩⟩, ⟨.polynomial 13, [15, 55, 68, 62, 51], ⟨139, true, (136439/500000)⟩⟩, ⟨.polynomial 16, [7, 61, 66, 63, 50], ⟨156, true, (34477/250000)⟩⟩, ⟨.polynomial 53, [66, 0, 62, 34, 37], ⟨146, true, (2749/20000)⟩⟩, ⟨.polynomial 54, [39, 72, 35, 7, 67, 29, 38], ⟨46, true, (194863/1000000)⟩⟩, ⟨.polynomial 55, [36, 71, 59, 0, 62, 73, 50], ⟨56, true, (117247/1000000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (117247/1000000)⟩, ⟨46, true, (194863/1000000)⟩, ⟨146, true, (2749/20000)⟩, ⟨156, true, (34477/250000)⟩, ⟨139, true, (136439/500000)⟩, ⟨259, true, (75711/500000)⟩, ⟨57, true, (198187/1000000)⟩, ⟨234, true, (115239/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [24, 72, 65, 10, 70, 15, 55], ⟨236, true, (86857/500000)⟩⟩, ⟨.polynomial 68, [42, 71, 38, 0, 70, 19, 41], ⟨246, true, (273783/1000000)⟩⟩, ⟨.polynomial 23, [77, 64, 14, 44, 22, 66, 42], ⟨47, true, (90933/500000)⟩⟩, ⟨.polynomial 59, [10, 41, 26, 69, 27, 67, 22], ⟨257, true, (78747/500000)⟩⟩, ⟨.polynomial 25, [1, 10, 68], ⟨45, true, (473053/1000000)⟩⟩, ⟨.polynomial 26, [5, 79, 8], ⟨15, true, (69631/200000)⟩⟩, ⟨.polynomial 27, [5, 76, 71], ⟨123, true, (179857/500000)⟩⟩, ⟨.polynomial 66, [5, 77, 9], ⟨124, true, (504233/1000000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (504233/1000000)⟩, ⟨123, true, (179857/500000)⟩, ⟨15, true, (69631/200000)⟩, ⟨45, true, (473053/1000000)⟩, ⟨257, true, (78747/500000)⟩, ⟨47, true, (90933/500000)⟩, ⟨246, true, (273783/1000000)⟩, ⟨236, true, (86857/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨124, true, (504233/1000000)⟩, ⟨123, true, (179857/500000)⟩, ⟨15, true, (69631/200000)⟩, ⟨45, true, (473053/1000000)⟩, ⟨257, true, (78747/500000)⟩, ⟨47, true, (90933/500000)⟩, ⟨236, true, (86857/500000)⟩, ⟨56, true, (117247/1000000)⟩, ⟨156, true, (34477/250000)⟩, ⟨139, true, (136439/500000)⟩, ⟨259, true, (75711/500000)⟩, ⟨234, true, (115239/1000000)⟩, ⟨256, true, (218579/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨135, false, (137697/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 15, 26, 27, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [12, 46, 8], ⟨125, true, (449487/1000000)⟩⟩, ⟨.polynomial 60, [17, 10, 22], ⟨359, false, (664607/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨13, true, (69631/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [34, 37, 51, 53, 57, 2, 13], ⟨256, true, (110077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [34, 45, 50, 10, 3, 47], ⟨156, true, (68987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [34, 45, 47, 23, 56, 8], ⟨57, true, (3098/15625)⟩⟩, ⟨.polynomial 41, [57, 4], ⟨39, true, (339347/1000000)⟩⟩, ⟨.polynomial 42, [10, 29], ⟨49, true, (51171/125000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (51171/125000)⟩, ⟨39, true, (339347/1000000)⟩, ⟨57, true, (3098/15625)⟩, ⟨156, true, (68987/500000)⟩, ⟨256, true, (110077/500000)⟩, ⟨13, true, (69631/200000)⟩, ⟨359, false, (664607/1000000)⟩, ⟨125, true, (449487/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [13, 2, 48], ⟨45, true, (236569/500000)⟩⟩, ⟨.polynomial 43, [16, 59, 4], ⟨15, true, (348221/1000000)⟩⟩, ⟨.polynomial 45, [6, 56, 5], ⟨125, true, (56391/125000)⟩⟩, ⟨.polynomial 67, [66, 59, 64, 3, 31], ⟨29, true, (55421/500000)⟩⟩, ⟨.polynomial 3, [9, 60, 5, 62, 43], ⟨36, true, (147523/1000000)⟩⟩, ⟨.polynomial 47, [24, 56, 14, 30, 26], ⟨235, true, (135737/500000)⟩⟩, ⟨.polynomial 48, [0, 58, 61, 31, 42], ⟨234, true, (28819/250000)⟩⟩, ⟨.polynomial 8, [66, 55, 6, 57, 44], ⟨57, true, (198289/1000000)⟩⟩]
def state32 : List Endpoint := [⟨57, true, (198289/1000000)⟩, ⟨234, true, (28819/250000)⟩, ⟨235, true, (135737/500000)⟩, ⟨36, true, (147523/1000000)⟩, ⟨29, true, (55421/500000)⟩, ⟨125, true, (56391/125000)⟩, ⟨15, true, (348221/1000000)⟩, ⟨45, true, (236569/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [5, 51, 20, 52, 41], ⟨259, true, (76041/500000)⟩⟩, ⟨.polynomial 13, [14, 53, 66, 60, 49], ⟨139, true, (34121/125000)⟩⟩, ⟨.polynomial 16, [7, 59, 64, 61, 48], ⟨156, true, (27641/200000)⟩⟩, ⟨.polynomial 53, [64, 0, 60, 33, 35], ⟨146, true, (137641/1000000)⟩⟩, ⟨.polynomial 54, [37, 70, 34, 7, 65, 27, 36], ⟨46, true, (19497/100000)⟩⟩, ⟨.polynomial 55, [35, 69, 57, 0, 60, 71, 48], ⟨56, true, (58633/500000)⟩⟩, ⟨.polynomial 56, [23, 70, 63, 10, 68, 15, 53], ⟨236, true, (43447/250000)⟩⟩, ⟨.polynomial 68, [40, 69, 37, 0, 68, 19, 39], ⟨246, true, (274833/1000000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (274833/1000000)⟩, ⟨236, true, (43447/250000)⟩, ⟨56, true, (58633/500000)⟩, ⟨46, true, (19497/100000)⟩, ⟨146, true, (137641/1000000)⟩, ⟨156, true, (27641/200000)⟩, ⟨139, true, (34121/125000)⟩, ⟨259, true, (76041/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [75, 62, 14, 42, 21, 64, 40], ⟨47, true, (91029/500000)⟩⟩, ⟨.polynomial 59, [10, 40, 25, 67, 26, 65, 38], ⟨257, true, (157903/1000000)⟩⟩, ⟨.polynomial 25, [1, 10, 66], ⟨45, true, (473347/1000000)⟩⟩, ⟨.polynomial 26, [5, 77, 8], ⟨15, true, (348471/1000000)⟩⟩, ⟨.polynomial 27, [5, 74, 69], ⟨123, true, (89947/250000)⟩⟩, ⟨.polynomial 66, [5, 75, 9], ⟨124, true, (252737/500000)⟩⟩, ⟨.polynomial 28, [26, 76, 11], ⟨125, true, (451359/1000000)⟩⟩, ⟨.polynomial 60, [47, 13, 52], ⟨359, false, (664517/1000000)⟩⟩]
def state34 : List Endpoint := [⟨359, false, (664517/1000000)⟩, ⟨125, true, (451359/1000000)⟩, ⟨124, true, (252737/500000)⟩, ⟨123, true, (89947/250000)⟩, ⟨15, true, (348471/1000000)⟩, ⟨45, true, (473347/1000000)⟩, ⟨257, true, (157903/1000000)⟩, ⟨47, true, (91029/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨359, false, (664517/1000000)⟩, ⟨125, true, (451359/1000000)⟩, ⟨124, true, (252737/500000)⟩, ⟨123, true, (89947/250000)⟩, ⟨15, true, (348471/1000000)⟩, ⟨45, true, (473347/1000000)⟩, ⟨257, true, (157903/1000000)⟩, ⟨47, true, (91029/500000)⟩, ⟨236, true, (43447/250000)⟩, ⟨56, true, (58633/500000)⟩, ⟨259, true, (76041/500000)⟩, ⟨234, true, (28819/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨135, false, (137697/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 17, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [4], ⟨13, true, (348471/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [31, 34, 48, 50, 54, 2, 11], ⟨256, true, (55233/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [31, 42, 47, 10, 3, 44], ⟨156, true, (69119/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [31, 42, 44, 20, 53, 8], ⟨57, true, (19833/100000)⟩⟩, ⟨.polynomial 41, [54, 4], ⟨39, true, (84843/250000)⟩⟩, ⟨.polynomial 42, [10, 26], ⟨49, true, (409623/1000000)⟩⟩, ⟨.polynomial 63, [13, 2, 45], ⟨45, true, (118347/250000)⟩⟩, ⟨.polynomial 43, [16, 56, 4], ⟨15, true, (43563/125000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (43563/125000)⟩, ⟨45, true, (118347/250000)⟩, ⟨49, true, (409623/1000000)⟩, ⟨39, true, (84843/250000)⟩, ⟨57, true, (19833/100000)⟩, ⟨156, true, (69119/500000)⟩, ⟨256, true, (55233/250000)⟩, ⟨13, true, (348471/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [6, 53, 5], ⟨125, true, (45217/100000)⟩⟩, ⟨.polynomial 67, [63, 56, 61, 3, 28], ⟨29, true, (27723/250000)⟩⟩, ⟨.polynomial 3, [9, 57, 5, 59, 40], ⟨36, true, (36899/250000)⟩⟩, ⟨.polynomial 47, [22, 53, 14, 27, 23], ⟨235, true, (271541/1000000)⟩⟩, ⟨.polynomial 48, [0, 55, 58, 28, 39], ⟨234, true, (115289/1000000)⟩⟩, ⟨.polynomial 8, [63, 52, 6, 54, 41], ⟨57, true, (99169/500000)⟩⟩, ⟨.polynomial 10, [5, 48, 20, 49, 38], ⟨259, true, (38111/250000)⟩⟩, ⟨.polynomial 13, [14, 50, 63, 57, 46], ⟨139, true, (273013/1000000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (273013/1000000)⟩, ⟨259, true, (38111/250000)⟩, ⟨57, true, (99169/500000)⟩, ⟨234, true, (115289/1000000)⟩, ⟨235, true, (271541/1000000)⟩, ⟨36, true, (36899/250000)⟩, ⟨29, true, (27723/250000)⟩, ⟨125, true, (45217/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [7, 56, 61, 58, 45], ⟨156, true, (8647/62500)⟩⟩, ⟨.polynomial 54, [33, 66, 30, 6, 61, 26, 32], ⟨46, true, (9751/50000)⟩⟩, ⟨.polynomial 55, [31, 65, 53, 0, 56, 67, 44], ⟨56, true, (4691/40000)⟩⟩, ⟨.polynomial 56, [22, 66, 59, 9, 64, 14, 49], ⟨236, true, (8691/50000)⟩⟩, ⟨.polynomial 23, [70, 57, 12, 37, 19, 59, 35], ⟨47, true, (182153/1000000)⟩⟩, ⟨.polynomial 59, [8, 35, 23, 62, 24, 60, 33], ⟨257, true, (79049/500000)⟩⟩, ⟨.polynomial 25, [1, 8, 61], ⟨45, true, (473491/1000000)⟩⟩, ⟨.polynomial 26, [4, 72, 6], ⟨15, true, (348627/1000000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (348627/1000000)⟩, ⟨45, true, (473491/1000000)⟩, ⟨257, true, (79049/500000)⟩, ⟨47, true, (182153/1000000)⟩, ⟨236, true, (8691/50000)⟩, ⟨56, true, (4691/40000)⟩, ⟨46, true, (9751/50000)⟩, ⟨156, true, (8647/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 27, [4, 69, 64], ⟨123, true, (17991/50000)⟩⟩, ⟨.polynomial 28, [23, 70, 8], ⟨125, true, (113071/250000)⟩⟩, ⟨.polynomial 60, [41, 10, 46], ⟨359, false, (83059/125000)⟩⟩, ⟨.polynomial 33, [3], ⟨13, true, (348627/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [58, 61, 75, 77, 81, 2, 13], ⟨256, true, (110669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [58, 69, 74, 9, 3, 71], ⟨156, true, (2162/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [58, 69, 71, 47, 80, 7], ⟨57, true, (198359/1000000)⟩⟩, ⟨.polynomial 41, [81, 4], ⟨39, true, (67877/200000)⟩⟩]
def state38 : List Endpoint := [⟨39, true, (67877/200000)⟩, ⟨57, true, (198359/1000000)⟩, ⟨156, true, (2162/15625)⟩, ⟨256, true, (110669/500000)⟩, ⟨13, true, (348627/1000000)⟩, ⟨359, false, (83059/125000)⟩, ⟨125, true, (113071/250000)⟩, ⟨123, true, (17991/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨39, true, (67877/200000)⟩, ⟨57, true, (198359/1000000)⟩, ⟨156, true, (2162/15625)⟩, ⟨256, true, (110669/500000)⟩, ⟨13, true, (348627/1000000)⟩, ⟨123, true, (17991/50000)⟩, ⟨45, true, (473491/1000000)⟩, ⟨257, true, (79049/500000)⟩, ⟨47, true, (182153/1000000)⟩, ⟨56, true, (4691/40000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨135, false, (137697/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨358, true, (1/5)⟩, ⟨46, false, (478277/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨157, false, (372179/1000000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 7, 9, 10, 11, 13, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [6, 18], ⟨49, true, (409747/1000000)⟩⟩, ⟨.polynomial 63, [9, 2, 36], ⟨45, true, (59189/125000)⟩⟩, ⟨.polynomial 43, [11, 46, 4], ⟨15, true, (348643/1000000)⟩⟩, ⟨.polynomial 45, [6, 44, 5], ⟨125, true, (226353/500000)⟩⟩, ⟨.polynomial 67, [53, 46, 51, 3, 20], ⟨29, true, (27729/250000)⟩⟩, ⟨.polynomial 3, [9, 47, 5, 49, 31], ⟨36, true, (147633/1000000)⟩⟩, ⟨.polynomial 8, [51, 41, 4, 43, 30], ⟨57, true, (198363/1000000)⟩⟩, ⟨.polynomial 10, [3, 37, 14, 38, 28], ⟨259, true, (152627/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (152627/1000000)⟩, ⟨57, true, (198363/1000000)⟩, ⟨36, true, (147633/1000000)⟩, ⟨29, true, (27729/250000)⟩, ⟨125, true, (226353/500000)⟩, ⟨15, true, (348643/1000000)⟩, ⟨45, true, (59189/125000)⟩, ⟨49, true, (409747/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [12, 39, 51, 46, 35], ⟨139, true, (54607/200000)⟩⟩, ⟨.polynomial 16, [5, 45, 50, 47, 34], ⟨156, true, (34607/250000)⟩⟩, ⟨.polynomial 54, [23, 54, 21, 4, 50, 19, 22], ⟨46, true, (39009/200000)⟩⟩, ⟨.polynomial 55, [22, 53, 42, 0, 45, 55, 34], ⟨56, true, (117279/1000000)⟩⟩, ⟨.polynomial 56, [17, 54, 48, 7, 53, 12, 38], ⟨236, true, (34767/200000)⟩⟩, ⟨.polynomial 23, [58, 46, 10, 27, 17, 48, 25], ⟨47, true, (182199/1000000)⟩⟩, ⟨.polynomial 25, [0, 7, 49], ⟨45, true, (236781/500000)⟩⟩, ⟨.polynomial 26, [3, 59, 5], ⟨15, true, (348707/1000000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (348707/1000000)⟩, ⟨45, true, (236781/500000)⟩, ⟨47, true, (182199/1000000)⟩, ⟨236, true, (34767/200000)⟩, ⟨56, true, (117279/1000000)⟩, ⟨46, true, (39009/200000)⟩, ⟨156, true, (34607/250000)⟩, ⟨139, true, (54607/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [3, 57, 52], ⟨123, true, (71967/200000)⟩⟩, ⟨.polynomial 28, [20, 58, 7], ⟨125, true, (226383/500000)⟩⟩, ⟨.polynomial 60, [30, 9, 35], ⟨359, false, (13289/20000)⟩⟩, ⟨.polynomial 33, [3], ⟨13, true, (348707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [48, 56, 64, 14, 6, 34, 53], ⟨467, true, (2203/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [48, 11, 65, 9, 67, 34, 61], ⟨346, true, (63033/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [48, 51, 64, 66, 70, 4, 14], ⟨256, true, (44309/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [48, 59, 64, 10, 5, 61], ⟨156, true, (34609/250000)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (34609/250000)⟩, ⟨256, true, (44309/200000)⟩, ⟨346, true, (63033/200000)⟩, ⟨467, true, (2203/20000)⟩, ⟨13, true, (348707/1000000)⟩, ⟨359, false, (13289/20000)⟩, ⟨125, true, (226383/500000)⟩, ⟨123, true, (71967/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [69, 5], ⟨39, true, (5303/15625)⟩⟩, ⟨.polynomial 42, [10, 43], ⟨49, true, (409809/1000000)⟩⟩, ⟨.polynomial 43, [14, 70, 2], ⟨15, true, (69743/200000)⟩⟩, ⟨.polynomial 45, [4, 68, 3], ⟨125, true, (452981/1000000)⟩⟩, ⟨.polynomial 67, [77, 70, 75, 2, 44], ⟨29, true, (6933/62500)⟩⟩, ⟨.polynomial 3, [9, 71, 4, 73, 55], ⟨36, true, (147651/1000000)⟩⟩, ⟨.polynomial 69, [8, 62, 69, 9, 52], ⟨468, true, (69557/500000)⟩⟩, ⟨.polynomial 16, [3, 67, 72, 69, 56], ⟨156, true, (69233/500000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (69233/500000)⟩, ⟨468, true, (69557/500000)⟩, ⟨36, true, (147651/1000000)⟩, ⟨29, true, (6933/62500)⟩, ⟨125, true, (452981/1000000)⟩, ⟨15, true, (69743/200000)⟩, ⟨49, true, (409809/1000000)⟩, ⟨39, true, (5303/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨156, true, (69233/500000)⟩, ⟨468, true, (69557/500000)⟩, ⟨36, true, (147651/1000000)⟩, ⟨29, true, (6933/62500)⟩, ⟨15, true, (69743/200000)⟩, ⟨39, true, (5303/15625)⟩, ⟨13, true, (348707/1000000)⟩, ⟨123, true, (71967/200000)⟩, ⟨56, true, (117279/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨135, false, (137697/200000)⟩, ⟨345, true, (62303/200000)⟩, ⟨347, true, (25103/200000)⟩, ⟨358, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨13, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 5, 7, 12, 15, 20, 42, 43, 44, 45, 46, 47, 51, 52, 55, 56, 58, 60, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [29, 0, 26, 10, 11], ⟨146, true, (137809/1000000)⟩⟩, ⟨.polynomial 54, [13, 34, 11, 3, 30, 9, 12], ⟨46, true, (195057/1000000)⟩⟩, ⟨.polynomial 55, [12, 33, 24, 0, 26, 35, 19], ⟨56, true, (58641/500000)⟩⟩, ⟨.polynomial 56, [10, 34, 29, 6, 33, 8, 22], ⟨236, true, (86921/500000)⟩⟩, ⟨.polynomial 23, [38, 27, 8, 17, 10, 29, 15], ⟨47, true, (182223/1000000)⟩⟩, ⟨.polynomial 70, [3, 38, 4], ⟨14, true, (212933/500000)⟩⟩, ⟨.polynomial 26, [3, 39, 6], ⟨15, true, (87187/250000)⟩⟩, ⟨.polynomial 27, [3, 37, 33], ⟨123, true, (179921/500000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (179921/500000)⟩, ⟨15, true, (87187/250000)⟩, ⟨14, true, (212933/500000)⟩, ⟨47, true, (182223/1000000)⟩, ⟨236, true, (86921/500000)⟩, ⟨56, true, (58641/500000)⟩, ⟨46, true, (195057/1000000)⟩, ⟨146, true, (137809/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [1], ⟨13, true, (87187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [29, 35, 42, 11, 4, 22, 32], ⟨467, true, (55077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [28, 35, 37, 23, 1, 4, 3], ⟨17, true, (90999/250000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (90999/250000)⟩, ⟨467, true, (55077/500000)⟩, ⟨13, true, (87187/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-212933/500000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-179921/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-1/5),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((63761/100000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((137697/200000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-43733/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-69557/500000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-195057/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-90999/250000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-182223/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-55077/500000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-137809/1000000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor24 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (212933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((212933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (179921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((179921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨358, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (63761/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((63761/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (137697/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((137697/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (43733/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((43733/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨468, true, (69557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((69557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (195057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((195057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (90999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((90999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (182223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((182223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (55077/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((55077/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (137809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((137809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(189827/1000000)), ((163681/1000000),(114257/500000)), ((24537/40000),(413847/500000)), ((23343/55000),(331621/500000)), ((367897/500000),(787957/1000000)), ((39201/62500),(691683/1000000)), ((78283/500000),(7067/40000)), ((123943/250000),(136239/250000)), ((666943/1000000),(220/251)), ((13503/25000),(398099/500000)), ((211/250),1), ((31/251),(105667/250000)), ((6079/12500),(538483/1000000)), ((11381/12500),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(116487/250000)), ((133513/250000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((73153/100000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(450629/1000000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,1,false,(116487/250000)⟩, ⟨2,2,true,(133513/250000)⟩, ⟨3,10,true,(176453/250000)⟩, ⟨4,10,true,(73153/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(116487/250000)), ((133513/250000),(220/251)), ((23343/55000),(331621/500000)), ((151977/250000),(787957/1000000)), ((76029/125000),(777211/1000000)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((73153/100000),1), ((31/251),(252263/500000)), ((370523/1000000),(137643/250000)), ((11381/12500),1)]
def cutGroup1 : List Cut := [⟨5,3,false,(331621/500000)⟩, ⟨6,4,false,(787957/1000000)⟩, ⟨7,11,false,(272781/500000)⟩, ⟨8,4,true,(151977/250000)⟩, ⟨8,5,false,(777211/1000000)⟩, ⟨8,12,false,(137643/250000)⟩, ⟨8,13,true,(11381/12500)⟩, ⟨9,11,false,(252263/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(16877/50000)), ((31/251),(116487/250000)), ((133513/250000),(220/251)), ((23343/55000),(331621/500000)), ((151977/250000),(787957/1000000)), ((76029/125000),(777211/1000000)), ((71133/500000),(89653/250000)), ((90343/250000),(136239/250000)), ((556819/1000000),(220/251)), ((236641/500000),(398099/500000)), ((73153/100000),1), ((31/251),(252263/500000)), ((370523/1000000),(137643/250000)), ((11381/12500),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(71133/500000)⟩, ⟨11,6,false,(89653/250000)⟩, ⟨11,7,false,(136239/250000)⟩, ⟨12,0,false,(16877/50000)⟩, ⟨12,7,true,(90343/250000)⟩, ⟨13,9,false,(398099/500000)⟩, ⟨14,8,true,(556819/1000000)⟩, ⟨15,9,true,(236641/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(189827/1000000)), ((31/251),(114257/500000)), ((133513/250000),(220/251)), ((23343/55000),(331621/500000)), ((151977/250000),(787957/1000000)), ((76029/125000),(777211/1000000)), ((78283/500000),(7067/40000)), ((123943/250000),(136239/250000)), ((556819/1000000),(220/251)), ((13503/25000),(398099/500000)), ((73153/100000),1), ((31/251),(252263/500000)), ((6079/12500),(137643/250000)), ((11381/12500),1)]
def cutGroup3 : List Cut := [⟨16,9,true,(520267/1000000)⟩, ⟨17,9,true,(13503/25000)⟩, ⟨18,0,false,(189827/1000000)⟩, ⟨18,6,false,(7067/40000)⟩, ⟨18,7,true,(123943/250000)⟩, ⟨18,12,true,(6079/12500)⟩, ⟨19,1,false,(114257/500000)⟩, ⟨19,6,true,(78283/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(189827/1000000)), ((31/251),(114257/500000)), ((24537/40000),(413847/500000)), ((23343/55000),(331621/500000)), ((151977/250000),(787957/1000000)), ((39201/62500),(777211/1000000)), ((78283/500000),(7067/40000)), ((123943/250000),(136239/250000)), ((666943/1000000),(220/251)), ((13503/25000),(398099/500000)), ((211/250),1), ((31/251),(105667/250000)), ((6079/12500),(137643/250000)), ((11381/12500),1)]
def cutGroup4 : List Cut := [⟨20,8,true,(666943/1000000)⟩, ⟨21,5,true,(39201/62500)⟩, ⟨22,2,true,(151977/250000)⟩, ⟨23,10,true,(733933/1000000)⟩, ⟨24,10,true,(211/250)⟩, ⟨25,2,true,(24537/40000)⟩, ⟨26,2,false,(413847/500000)⟩, ⟨26,11,false,(105667/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨27,4,true,(129579/200000)⟩, ⟨28,4,true,(367897/500000)⟩, ⟨28,5,false,(691683/1000000)⟩, ⟨28,12,false,(538483/1000000)⟩, ⟨29,1,true,(163681/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor30.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor30 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  exact coordinate_false p hbox hs hstate44


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmmmm
