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

/-! The scalar contradiction of the HA/EF route Rpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (5,6,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩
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
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (5,6,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central false, .hull 5, .hull 6, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (12481837343/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((12481837343/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,9) 6
def clause : Clause := [[(1,[19]), (-1,[16]), (-1,[169]), (-1,[69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (1,[46, 19]), (-1,[49, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,1,6,7,9⟩
def clause : Clause := [[(-1,[16, 79]), (-1,[17, 69]), (1,[19, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(1,[46, 156]), (-1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(-1,[135, 69]), (-1,[159, 36]), (1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 1 6 9
def clause : Clause := [[(-1,[16, 249]), (-1,[169, 24]), (-1,[69, 124]), (1,[19, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 1 6 9
def clause : Clause := [[(-1,[16, 259]), (-1,[169, 25]), (-1,[69, 125]), (1,[19, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 2 5 7 9
def clause : Clause := [[(-1,[257, 469]), (-1,[579, 246]), (1,[279, 456]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 1 6 9
def clause : Clause := [[(-1,[16, 479]), (1,[169, 47]), (-1,[69, 147]), (-1,[19, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 0 4 1 9
def clause : Clause := [[(-1,[14, 579]), (-1,[149, 57]), (-1,[19, 457]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (-1,[124, 69]), (1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (-1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (6,0,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (1,9,5,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (1,4,3,2,0) false (25281/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (4,5,9,1,0) true (5215327031/3937562500)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(-1,[26, 79]), (-1,[27, 69]), (1,[29, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(1,[46, 167]), (-1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(-1,[57, 179]), (-1,[17, 579]), (1,[79, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (-1,[157, 24]), (1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (-1,[579, 24]), (1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(-1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 4 5 1 9
def clause : Clause := [[(-1,[145, 69]), (-1,[159, 46]), (1,[149, 56]), (-1,[459, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 0 2 6 9
def clause : Clause := [[(-1,[26, 149]), (1,[269, 14]), (-1,[69, 124]), (-1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(1,[67]), (-1,[79]), (-1,[69]), (1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (1,[469]), (-1,[149]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,5,1,6,9⟩
def clause : Clause := [[(-1,[15, 69]), (1,[56, 19]), (-1,[59, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 5 1 7 9
def clause : Clause := [[(-1,[157, 69]), (1,[179, 56]), (-1,[579, 16]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(1,[46]), (-1,[69]), (-1,[49]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (1,[25, 46]), (-1,[26, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,0,5,1,7⟩
def clause : Clause := [[(1,[59, 179]), (-1,[19, 579]), (-1,[79, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (-1,[69, 157]), (1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 6 0 5 7 9
def clause : Clause := [[(-1,[57, 169]), (-1,[579, 16]), (1,[79, 156]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(-1,[46, 569]), (1,[56, 469]), (-1,[69, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (-1,[16, 567]), (1,[67, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(1,[56, 169]), (-1,[16, 569]), (-1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (-1,[17, 279]), (1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (-1,[67, 579]), (1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 2 4 5 7
def clause : Clause := [[(1,[245, 67]), (-1,[457, 26]), (-1,[257, 46]), (-1,[247, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,2,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 4 3 2 0 false (83/125) (38/125) (38/125) (25281/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,3) false (83/125) (4435883/10040000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,4,3) false (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 1 4 3 true
              [(-1,[5]), (-1,[2, 3]), (1,[2, 5])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_gap_clause hs 4 5 9 1 0 true (38/125) (38/125) (66/125) (1071347/31500500) (5215327031/3937562500) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by norm_num) (by
        intro _
        have hg2 := cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])
        change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,0)) at hg2
        rw [← signed_areaVars_index (4,1,0) true hs (by decide) (by decide +kernel)] at hg2
        have hg3 := cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
                have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
                        [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
                        (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
                        (by decide +kernel) (by decide +kernel) hbox
                norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
                exact hh)
        change areaVars W (areaIndex (5,1,0)) ≤ (((41580/63001):ℚ):ℝ) at hg3
        rw [← signed_areaVars_index (5,1,0) true hs (by decide) (by decide +kernel)] at hg3
        have he : sgArea true (Bracket.eval W (4,5,0))-sgArea true (Bracket.eval W (4,5,1)) =
            sgArea true (Bracket.eval W (4,1,0))-sgArea true (Bracket.eval W (5,1,0)) := by
          norm_num [sgArea,Bracket.eval,sarea] <;> ring
        rw [he]
        norm_num at hg2 hg3 ⊢
        linarith only [hg2,hg3]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 19], ⟨67, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [13, 41, 22], ⟨46, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [11, 42, 38], ⟨169, false, (247407/1000000)⟩⟩, ⟨.polynomial 3, [6, 26, 22], ⟨567, false, (35203/100000)⟩⟩, ⟨.polynomial 4, [51, 42, 50, 45, 14], ⟨39, true, (32903/125000)⟩⟩, ⟨.polynomial 5, [51, 41, 0, 45, 14], ⟨36, true, (2327/20000)⟩⟩, ⟨.polynomial 6, [51, 42, 50, 46, 15], ⟨46, true, (41757/200000)⟩⟩, ⟨.polynomial 7, [16, 6, 46, 43, 47], ⟨79, false, (434671/1000000)⟩⟩]
def state0 : List Endpoint := [⟨79, false, (434671/1000000)⟩, ⟨46, true, (41757/200000)⟩, ⟨36, true, (2327/20000)⟩, ⟨39, true, (32903/125000)⟩, ⟨567, false, (35203/100000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨46, false, (380989/1000000)⟩, ⟨67, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 29, 1, 42, 20], ⟨246, true, (96897/500000)⟩⟩, ⟨.polynomial 9, [54, 28, 2, 29, 11], ⟨47, true, (160417/1000000)⟩⟩, ⟨.polynomial 10, [44, 29, 1, 30, 12], ⟨247, true, (120477/1000000)⟩⟩, ⟨.polynomial 11, [46, 27, 43, 33, 15], ⟨259, true, (105319/1000000)⟩⟩, ⟨.polynomial 12, [42, 28, 40, 34, 16], ⟨359, true, (108827/1000000)⟩⟩, ⟨.polynomial 13, [58, 29, 51, 38, 23], ⟨149, true, (75001/500000)⟩⟩, ⟨.polynomial 14, [57, 35, 54, 38, 12], ⟨156, true, (8513/62500)⟩⟩, ⟨.polynomial 15, [55, 33, 51, 36, 12], ⟨46, true, (209751/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (209751/1000000)⟩, ⟨156, true, (8513/62500)⟩, ⟨149, true, (75001/500000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨259, true, (105319/1000000)⟩, ⟨247, true, (120477/1000000)⟩, ⟨47, true, (160417/1000000)⟩, ⟨246, true, (96897/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 34, 52, 37, 14], ⟨169, true, (8513/62500)⟩⟩, ⟨.polynomial 16, [61, 33, 55, 39, 18], ⟨59, true, (25153/250000)⟩⟩, ⟨.polynomial 17, [46, 54, 34, 12, 5, 58, 23], ⟨56, true, (5087/50000)⟩⟩, ⟨.polynomial 18, [35, 9, 5, 61, 41, 58, 11], ⟨145, true, (126109/1000000)⟩⟩, ⟨.polynomial 19, [60, 53, 3, 73, 56, 54, 29], ⟨246, true, (42853/200000)⟩⟩, ⟨.polynomial 20, [61, 9, 4, 73, 57, 53, 30], ⟨256, true, (152951/1000000)⟩⟩, ⟨.polynomial 21, [43, 53, 41, 54, 42, 0, 30], ⟨167, true, (52907/500000)⟩⟩, ⟨.polynomial 22, [75, 43, 54, 68, 72, 3, 30], ⟨57, true, (26361/250000)⟩⟩]
def state2 : List Endpoint := [⟨57, true, (26361/250000)⟩, ⟨167, true, (52907/500000)⟩, ⟨256, true, (152951/1000000)⟩, ⟨246, true, (42853/200000)⟩, ⟨145, true, (126109/1000000)⟩, ⟨56, true, (5087/50000)⟩, ⟨59, true, (25153/250000)⟩, ⟨169, true, (8513/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 42, 39, 3, 12, 43, 27], ⟨279, true, (103467/1000000)⟩⟩, ⟨.polynomial 24, [65, 42, 61, 45, 63, 44, 22], ⟨47, true, (21849/125000)⟩⟩, ⟨.polynomial 25, [71, 41, 12, 2, 64, 49, 37], ⟨157, true, (25331/200000)⟩⟩, ⟨.polynomial 26, [80, 10, 61, 63, 78, 45, 39], ⟨269, true, (123327/1000000)⟩⟩, ⟨.polynomial 27, [2, 4, 51], ⟨45, true, (93309/250000)⟩⟩, ⟨.polynomial 28, [41, 13, 69], ⟨146, false, (225119/500000)⟩⟩, ⟨.polynomial 29, [42, 4, 50], ⟨17, false, (485197/1000000)⟩⟩, ⟨.polynomial 30, [76, 40, 17], ⟨49, true, (82119/200000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (82119/200000)⟩, ⟨17, false, (485197/1000000)⟩, ⟨146, false, (225119/500000)⟩, ⟨45, true, (93309/250000)⟩, ⟨269, true, (123327/1000000)⟩, ⟨157, true, (25331/200000)⟩, ⟨47, true, (21849/125000)⟩, ⟨279, true, (103467/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [13, 72, 17], ⟨15, true, (82737/250000)⟩⟩, ⟨.polynomial 32, [73, 70, 10], ⟨17, true, (145907/500000)⟩⟩, ⟨.polynomial 33, [74, 70, 17], ⟨19, true, (10069/31250)⟩⟩, ⟨.polynomial 34, [24, 10, 52], ⟨249, true, (19809/62500)⟩⟩, ⟨.polynomial 35, [56, 55, 13], ⟨146, true, (145907/500000)⟩⟩, ⟨.polynomial 36, [36, 33], ⟨56, false, (46697/200000)⟩⟩, ⟨.polynomial 37, [4, 47], ⟨79, true, (168183/1000000)⟩⟩, ⟨.polynomial 38, [4, 8], ⟨179, true, (42347/250000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (42347/250000)⟩, ⟨79, true, (168183/1000000)⟩, ⟨56, false, (46697/200000)⟩, ⟨146, true, (145907/500000)⟩, ⟨249, true, (19809/62500)⟩, ⟨19, true, (10069/31250)⟩, ⟨17, true, (145907/500000)⟩, ⟨15, true, (82737/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (42347/250000)⟩, ⟨79, true, (168183/1000000)⟩, ⟨56, false, (46697/200000)⟩, ⟨146, true, (145907/500000)⟩, ⟨249, true, (19809/62500)⟩, ⟨19, true, (10069/31250)⟩, ⟨17, true, (145907/500000)⟩, ⟨15, true, (82737/250000)⟩, ⟨49, true, (82119/200000)⟩, ⟨146, false, (225119/500000)⟩, ⟨45, true, (93309/250000)⟩, ⟨269, true, (123327/1000000)⟩, ⟨157, true, (25331/200000)⟩, ⟨47, true, (21849/125000)⟩, ⟨57, true, (26361/250000)⟩, ⟨167, true, (52907/500000)⟩, ⟨56, true, (5087/50000)⟩, ⟨59, true, (25153/250000)⟩, ⟨46, true, (209751/1000000)⟩, ⟨149, true, (75001/500000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨36, true, (2327/20000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 21, 22, 24, 26, 27, 34, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 71, 72, 74, 76, 80, 85, 88, 90, 92, 93] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [43, 9], ⟨145, true, (156207/1000000)⟩⟩, ⟨.polynomial 40, [8], ⟨13, true, (82737/250000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (843793/1000000)⟩⟩, ⟨.polynomial 42, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [40, 49, 56, 25, 21, 24, 41], ⟨569, true, (48151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [39, 8, 57, 23, 39], ⟨46, false, (14727/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, false⟩, [40, 9, 58, 24, 13, 5], ⟨156, true, (36887/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, true⟩, [41, 10, 59, 25, 12, 26], ⟨169, true, (28679/200000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (28679/200000)⟩, ⟨156, true, (36887/250000)⟩, ⟨46, false, (14727/40000)⟩, ⟨569, true, (48151/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (843793/1000000)⟩, ⟨13, true, (82737/250000)⟩, ⟨145, true, (156207/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [42, 48, 14, 21, 65, 58], ⟨247, true, (132247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [43, 49, 15, 22, 63, 56], ⟨347, true, (137499/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 50, 16, 23, 27, 51, 47], ⟨579, true, (4697/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,4, false⟩, [43, 3, 62, 63, 64, 19], ⟨46, true, (237023/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [44, 4, 63, 64, 69, 62, 16], ⟨246, true, (26363/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,1, true⟩, [45, 5, 64, 65, 47, 32], ⟨146, false, (7953/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [46, 6, 65, 66, 28, 26, 3], ⟨567, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [46, 57, 63, 6, 70, 3, 31], ⟨67, true, (57043/500000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (57043/500000)⟩, ⟨567, true, (52383/500000)⟩, ⟨146, false, (7953/20000)⟩, ⟨246, true, (26363/100000)⟩, ⟨46, true, (237023/1000000)⟩, ⟨579, true, (4697/50000)⟩, ⟨347, true, (137499/1000000)⟩, ⟨247, true, (132247/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 58, 64, 7, 27, 54, 11], ⟨679, true, (124569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 57, 61, 7, 37, 58, 54], ⟨579, true, (11843/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [44, 3, 57, 60, 75, 74, 73], ⟨27, true, (3003/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [5, 34, 58, 59, 72, 7], ⟨47, true, (108871/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,9, false⟩, [6, 35, 59, 60, 53, 25, 71], ⟨79, false, (349629/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 36, 60, 61, 71, 8], ⟨247, true, (174903/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [8, 37, 61, 62, 21, 65], ⟨457, true, (101783/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [9, 38, 62, 63, 42, 61], ⟨479, true, (25083/250000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (25083/250000)⟩, ⟨457, true, (101783/1000000)⟩, ⟨247, true, (174903/1000000)⟩, ⟨79, false, (349629/1000000)⟩, ⟨47, true, (108871/500000)⟩, ⟨27, true, (3003/25000)⟩, ⟨579, true, (11843/125000)⟩, ⟨679, true, (124569/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,6, true⟩, [10, 39, 63, 64, 50, 17], ⟨567, false, (12593/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 40, 64, 65, 11], ⟨167, false, (4233/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [12, 41, 65, 66, 50, 18], ⟨679, false, (134123/500000)⟩⟩, ⟨.polynomial 43, [80, 23], ⟨124, true, (146799/250000)⟩⟩, ⟨.polynomial 44, [38, 62], ⟨145, true, (161049/1000000)⟩⟩, ⟨.polynomial 0, [13, 68], ⟨14, true, (44621/62500)⟩⟩, ⟨.polynomial 45, [10, 31, 6], ⟨49, true, (486257/1000000)⟩⟩, ⟨.polynomial 46, [83, 15, 46], ⟨17, true, (3129/10000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (3129/10000)⟩, ⟨49, true, (486257/1000000)⟩, ⟨14, true, (44621/62500)⟩, ⟨145, true, (161049/1000000)⟩, ⟨124, true, (146799/250000)⟩, ⟨679, false, (134123/500000)⟩, ⟨167, false, (4233/20000)⟩, ⟨567, false, (12593/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (3129/10000)⟩, ⟨49, true, (486257/1000000)⟩, ⟨14, true, (44621/62500)⟩, ⟨145, true, (161049/1000000)⟩, ⟨124, true, (146799/250000)⟩, ⟨679, false, (134123/500000)⟩, ⟨167, false, (4233/20000)⟩, ⟨567, false, (12593/50000)⟩, ⟨479, true, (25083/250000)⟩, ⟨457, true, (101783/1000000)⟩, ⟨247, true, (174903/1000000)⟩, ⟨79, false, (349629/1000000)⟩, ⟨27, true, (3003/25000)⟩, ⟨579, true, (11843/125000)⟩, ⟨679, true, (124569/1000000)⟩, ⟨67, true, (57043/500000)⟩, ⟨567, true, (52383/500000)⟩, ⟨146, false, (7953/20000)⟩, ⟨246, true, (26363/100000)⟩, ⟨169, true, (28679/200000)⟩, ⟨46, false, (14727/40000)⟩, ⟨12, false, (249/1000)⟩, ⟨13, true, (82737/250000)⟩, ⟨179, true, (42347/250000)⟩, ⟨79, true, (168183/1000000)⟩, ⟨56, false, (46697/200000)⟩, ⟨146, true, (145907/500000)⟩, ⟨57, true, (26361/250000)⟩, ⟨56, true, (5087/50000)⟩, ⟨359, true, (108827/1000000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨149, false, (12481837343/24200000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 24, 26, 28, 30, 32, 33, 34, 35, 46, 48, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 78, 80, 81, 83, 84, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [52, 51, 19], ⟨19, true, (65879/200000)⟩⟩, ⟨.polynomial 47, [11, 50, 10], ⟨245, true, (184843/500000)⟩⟩, ⟨.polynomial 3, [11, 47, 18], ⟨456, true, (299549/1000000)⟩⟩, ⟨.polynomial 48, [48, 11, 17], ⟨469, true, (317901/1000000)⟩⟩, ⟨.polynomial 49, [58, 28, 16, 55, 35], ⟨29, true, (175083/1000000)⟩⟩, ⟨.polynomial 50, [58, 4, 27, 6, 47], ⟨39, true, (168733/500000)⟩⟩, ⟨.polynomial 5, [28, 57, 0, 58, 46], ⟨36, true, (143427/1000000)⟩⟩, ⟨.polynomial 6, [9, 58, 8, 59, 47], ⟨46, true, (4024/15625)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (4024/15625)⟩, ⟨36, true, (143427/1000000)⟩, ⟨39, true, (168733/500000)⟩, ⟨29, true, (175083/1000000)⟩, ⟨469, true, (317901/1000000)⟩, ⟨456, true, (299549/1000000)⟩, ⟨245, true, (184843/500000)⟩, ⟨19, true, (65879/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [10, 53, 0, 54, 25], ⟨47, true, (113601/500000)⟩⟩, ⟨.polynomial 10, [13, 54, 27, 55, 26], ⟨247, true, (99493/500000)⟩⟩, ⟨.polynomial 51, [13, 55, 7, 56, 27], ⟨457, true, (107721/1000000)⟩⟩, ⟨.polynomial 11, [9, 55, 61, 58, 46], ⟨259, true, (120429/1000000)⟩⟩, ⟨.polynomial 14, [40, 38, 64, 9, 32], ⟨156, true, (156303/1000000)⟩⟩, ⟨.polynomial 52, [65, 58, 28, 39, 33], ⟨167, true, (22783/200000)⟩⟩, ⟨.polynomial 15, [66, 10, 65, 40, 34], ⟨169, true, (38503/250000)⟩⟩, ⟨.polynomial 53, [42, 38, 15, 28, 26], ⟨157, true, (33969/250000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (33969/250000)⟩, ⟨169, true, (38503/250000)⟩, ⟨167, true, (22783/200000)⟩, ⟨156, true, (156303/1000000)⟩, ⟨259, true, (120429/1000000)⟩, ⟨457, true, (107721/1000000)⟩, ⟨247, true, (99493/500000)⟩, ⟨47, true, (113601/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [62, 30, 61, 39, 22], ⟨479, true, (64583/500000)⟩⟩, ⟨.polynomial 16, [18, 61, 16, 64, 50], ⟨59, true, (14707/100000)⟩⟩, ⟨.polynomial 55, [68, 9, 2, 74, 67, 20, 61], ⟨127, true, (12207/50000)⟩⟩, ⟨.polynomial 56, [68, 20, 32, 75, 7, 10, 62], ⟨279, true, (25451/200000)⟩⟩, ⟨.polynomial 57, [1, 71, 43, 74, 0, 72, 51], ⟨129, true, (82103/250000)⟩⟩, ⟨.polynomial 17, [69, 72, 65, 14, 50, 73, 57], ⟨56, true, (105389/1000000)⟩⟩, ⟨.polynomial 58, [25, 73, 66, 14, 69, 74, 47], ⟨149, true, (20377/100000)⟩⟩, ⟨.polynomial 18, [67, 14, 0, 50, 70, 23, 34], ⟨145, true, (205119/1000000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (205119/1000000)⟩, ⟨149, true, (20377/100000)⟩, ⟨56, true, (105389/1000000)⟩, ⟨129, true, (82103/250000)⟩, ⟨279, true, (25451/200000)⟩, ⟨127, true, (12207/50000)⟩, ⟨59, true, (14707/100000)⟩, ⟨479, true, (64583/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨145, true, (205119/1000000)⟩, ⟨149, true, (20377/100000)⟩, ⟨56, true, (105389/1000000)⟩, ⟨129, true, (82103/250000)⟩, ⟨279, true, (25451/200000)⟩, ⟨59, true, (14707/100000)⟩, ⟨479, true, (64583/500000)⟩, ⟨169, true, (38503/250000)⟩, ⟨167, true, (22783/200000)⟩, ⟨156, true, (156303/1000000)⟩, ⟨457, true, (107721/1000000)⟩, ⟨247, true, (99493/500000)⟩, ⟨47, true, (113601/500000)⟩, ⟨46, true, (4024/15625)⟩, ⟨29, true, (175083/1000000)⟩, ⟨19, true, (65879/200000)⟩, ⟨14, true, (44621/62500)⟩, ⟨124, true, (146799/250000)⟩, ⟨679, false, (134123/500000)⟩, ⟨567, false, (12593/50000)⟩, ⟨27, true, (3003/25000)⟩, ⟨579, true, (11843/125000)⟩, ⟨679, true, (124569/1000000)⟩, ⟨67, true, (57043/500000)⟩, ⟨567, true, (52383/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨79, true, (168183/1000000)⟩, ⟨146, true, (145907/500000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 19, 23, 26, 28, 29, 31, 36, 37, 38, 39, 40, 45, 48, 50, 54, 55, 56, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [47, 41, 43, 16, 20, 0, 33], ⟨57, true, (122289/1000000)⟩⟩, ⟨.polynomial 59, [47, 2, 45, 18, 15, 28, 38], ⟨269, true, (82771/500000)⟩⟩, ⟨.polynomial 25, [18, 23, 3, 1, 17, 12, 38], ⟨157, true, (152553/1000000)⟩⟩, ⟨.polynomial 60, [51, 28, 19], ⟨124, true, (312803/500000)⟩⟩, ⟨.polynomial 27, [16, 3, 14], ⟨45, true, (114303/250000)⟩⟩, ⟨.polynomial 29, [42, 17, 46], ⟨17, false, (432787/1000000)⟩⟩, ⟨.polynomial 61, [18, 32, 12], ⟨49, true, (524551/1000000)⟩⟩, ⟨.polynomial 31, [9, 52, 16], ⟨15, true, (88673/250000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (88673/250000)⟩, ⟨49, true, (524551/1000000)⟩, ⟨17, false, (432787/1000000)⟩, ⟨45, true, (114303/250000)⟩, ⟨124, true, (312803/500000)⟩, ⟨157, true, (152553/1000000)⟩, ⟨269, true, (82771/500000)⟩, ⟨57, true, (122289/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [53, 31, 16], ⟨17, true, (321001/1000000)⟩⟩, ⟨.polynomial 33, [54, 53, 16], ⟨19, true, (85003/250000)⟩⟩, ⟨.polynomial 62, [39, 54, 28], ⟨79, false, (65677/200000)⟩⟩, ⟨.polynomial 34, [22, 15, 17], ⟨249, true, (455407/1000000)⟩⟩, ⟨.polynomial 63, [22, 52, 36], ⟨456, true, (305487/1000000)⟩⟩, ⟨.polynomial 35, [54, 53, 21], ⟨146, true, (59983/200000)⟩⟩, ⟨.polynomial 64, [0, 44, 42], ⟨149, false, (257241/500000)⟩⟩, ⟨.polynomial 65, [55, 21, 37], ⟨469, true, (69347/200000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (69347/200000)⟩, ⟨149, false, (257241/500000)⟩, ⟨146, true, (59983/200000)⟩, ⟨456, true, (305487/1000000)⟩, ⟨249, true, (455407/1000000)⟩, ⟨79, false, (65677/200000)⟩, ⟨19, true, (85003/250000)⟩, ⟨17, true, (321001/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [45, 35], ⟨56, false, (50789/250000)⟩⟩, ⟨.polynomial 38, [7, 11], ⟨179, true, (196167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [55, 4, 63, 31, 55], ⟨46, false, (180037/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, false⟩, [56, 5, 64, 32, 11, 19], ⟨156, true, (166607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [57, 6, 65, 33, 25, 62, 59], ⟨569, true, (14317/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, true⟩, [58, 7, 66, 34, 11, 22], ⟨169, true, (160593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [59, 63, 13, 34, 70, 18], ⟨247, true, (20861/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [60, 64, 14, 35, 18, 23], ⟨457, true, (2959/25000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (2959/25000)⟩, ⟨247, true, (20861/100000)⟩, ⟨169, true, (160593/1000000)⟩, ⟨569, true, (14317/125000)⟩, ⟨156, true, (166607/1000000)⟩, ⟨46, false, (180037/500000)⟩, ⟨179, true, (196167/1000000)⟩, ⟨56, false, (50789/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 65, 15, 36, 29, 66, 63], ⟨579, true, (49839/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,4, false⟩, [60, 3, 69, 70, 41, 18], ⟨46, true, (265753/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,5, false⟩, [61, 4, 70, 71, 18, 31], ⟨56, true, (107667/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [62, 5, 71, 72, 75, 23, 15], ⟨246, true, (2023/6250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,1, true⟩, [63, 6, 72, 73, 65, 29], ⟨146, false, (6033/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [64, 7, 73, 74, 28, 26, 4], ⟨567, true, (59701/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [64, 6, 73, 7, 76, 4, 3], ⟨67, true, (60359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [65, 7, 74, 8, 45, 24, 36], ⟨79, true, (202753/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (202753/1000000)⟩, ⟨67, true, (60359/500000)⟩, ⟨567, true, (59701/500000)⟩, ⟨146, false, (6033/15625)⟩, ⟨246, true, (2023/6250)⟩, ⟨56, true, (107667/1000000)⟩, ⟨46, true, (265753/1000000)⟩, ⟨579, true, (49839/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [66, 8, 75, 9, 30, 16, 11], ⟨679, true, (154581/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [4, 41, 73, 74, 49, 7], ⟨47, true, (23597/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 42, 74, 75, 30, 6], ⟨247, true, (228647/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [6, 43, 75, 76, 35, 22], ⟨457, true, (24597/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [7, 44, 76, 77, 37, 20], ⟨479, true, (33149/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,6, true⟩, [8, 45, 77, 78, 68, 17], ⟨567, false, (119359/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [9, 46, 78, 79, 9], ⟨167, false, (12507/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [10, 47, 79, 80, 24, 67], ⟨179, false, (65247/200000)⟩⟩]
def state16 : List Endpoint := [⟨179, false, (65247/200000)⟩, ⟨167, false, (12507/62500)⟩, ⟨567, false, (119359/500000)⟩, ⟨479, true, (33149/250000)⟩, ⟨457, true, (24597/200000)⟩, ⟨247, true, (228647/1000000)⟩, ⟨47, true, (23597/100000)⟩, ⟨679, true, (154581/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨179, false, (65247/200000)⟩, ⟨167, false, (12507/62500)⟩, ⟨567, false, (119359/500000)⟩, ⟨479, true, (33149/250000)⟩, ⟨457, true, (24597/200000)⟩, ⟨247, true, (228647/1000000)⟩, ⟨47, true, (23597/100000)⟩, ⟨679, true, (154581/1000000)⟩, ⟨79, true, (202753/1000000)⟩, ⟨67, true, (60359/500000)⟩, ⟨567, true, (59701/500000)⟩, ⟨146, false, (6033/15625)⟩, ⟨56, true, (107667/1000000)⟩, ⟨579, true, (49839/500000)⟩, ⟨169, true, (160593/1000000)⟩, ⟨156, true, (166607/1000000)⟩, ⟨46, false, (180037/500000)⟩, ⟨179, true, (196167/1000000)⟩, ⟨56, false, (50789/250000)⟩, ⟨149, false, (257241/500000)⟩, ⟨146, true, (59983/200000)⟩, ⟨79, false, (65677/200000)⟩, ⟨124, true, (312803/500000)⟩, ⟨57, true, (122289/1000000)⟩, ⟨145, true, (205119/1000000)⟩, ⟨129, true, (82103/250000)⟩, ⟨279, true, (25451/200000)⟩, ⟨59, true, (14707/100000)⟩, ⟨167, true, (22783/200000)⟩, ⟨29, true, (175083/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 20, 21, 22, 23, 25, 26, 29, 36, 39, 40, 43, 44, 45, 48, 54, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [33, 7, 3, 42, 50, 48, 29], ⟨27, true, (7807/62500)⟩⟩, ⟨.polynomial 0, [10, 43], ⟨14, true, (90071/125000)⟩⟩, ⟨.polynomial 45, [8, 10, 5], ⟨49, true, (571319/1000000)⟩⟩, ⟨.polynomial 66, [15, 50, 18], ⟨15, true, (183637/500000)⟩⟩, ⟨.polynomial 46, [51, 13, 32], ⟨17, true, (327633/1000000)⟩⟩, ⟨.polynomial 2, [52, 51, 19], ⟨19, true, (346593/1000000)⟩⟩, ⟨.polynomial 67, [11, 32, 9], ⟨249, true, (244249/500000)⟩⟩, ⟨.polynomial 3, [11, 49, 17], ⟨456, true, (335387/1000000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (335387/1000000)⟩, ⟨249, true, (244249/500000)⟩, ⟨19, true, (346593/1000000)⟩, ⟨17, true, (327633/1000000)⟩, ⟨15, true, (183637/500000)⟩, ⟨49, true, (571319/1000000)⟩, ⟨14, true, (90071/125000)⟩, ⟨27, true, (7807/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [50, 11, 15], ⟨469, true, (380177/1000000)⟩⟩, ⟨.polynomial 49, [57, 17, 8, 55, 41], ⟨29, true, (49747/250000)⟩⟩, ⟨.polynomial 6, [8, 56, 7, 57, 47], ⟨46, true, (69303/250000)⟩⟩, ⟨.polynomial 68, [7, 57, 38, 58, 48], ⟨56, true, (110367/1000000)⟩⟩, ⟨.polynomial 9, [10, 54, 1, 55, 23], ⟨47, true, (30041/125000)⟩⟩, ⟨.polynomial 14, [1, 33, 60, 5, 29], ⟨156, true, (178551/1000000)⟩⟩, ⟨.polynomial 52, [61, 56, 23, 34, 30], ⟨167, true, (124569/1000000)⟩⟩, ⟨.polynomial 15, [62, 6, 61, 35, 31], ⟨169, true, (87827/500000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (87827/500000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨156, true, (178551/1000000)⟩, ⟨47, true, (30041/125000)⟩, ⟨56, true, (110367/1000000)⟩, ⟨46, true, (69303/250000)⟩, ⟨29, true, (49747/250000)⟩, ⟨469, true, (380177/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [39, 33, 11, 29, 37], ⟨157, true, (172501/1000000)⟩⟩, ⟨.polynomial 69, [60, 27, 59, 0, 18], ⟨457, true, (67829/500000)⟩⟩, ⟨.polynomial 54, [61, 25, 60, 35, 19], ⟨479, true, (81503/500000)⟩⟩, ⟨.polynomial 16, [16, 60, 13, 63, 38], ⟨59, true, (6637/40000)⟩⟩, ⟨.polynomial 70, [13, 61, 45, 64, 39], ⟨259, true, (36917/250000)⟩⟩, ⟨.polynomial 56, [66, 18, 34, 71, 0, 8, 61], ⟨279, true, (151647/1000000)⟩⟩, ⟨.polynomial 71, [39, 72, 0, 20, 47, 9, 60], ⟨127, true, (16361/62500)⟩⟩, ⟨.polynomial 57, [0, 69, 40, 71, 1, 70, 55], ⟨129, true, (185099/500000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (185099/500000)⟩, ⟨127, true, (16361/62500)⟩, ⟨279, true, (151647/1000000)⟩, ⟨259, true, (36917/250000)⟩, ⟨59, true, (6637/40000)⟩, ⟨479, true, (81503/500000)⟩, ⟨457, true, (67829/500000)⟩, ⟨157, true, (172501/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [48, 70, 65, 13, 68, 71, 42], ⟨149, true, (65843/250000)⟩⟩, ⟨.polynomial 72, [8, 71, 38, 72, 66, 34, 25], ⟨56, true, (112003/1000000)⟩⟩, ⟨.polynomial 18, [67, 13, 1, 49, 70, 21, 47], ⟨145, true, (258927/1000000)⟩⟩, ⟨.polynomial 22, [76, 70, 72, 25, 26, 0, 62], ⟨57, true, (131783/1000000)⟩⟩, ⟨.polynomial 59, [76, 3, 74, 50, 18, 48, 67], ⟨269, true, (47263/250000)⟩⟩, ⟨.polynomial 25, [27, 42, 4, 1, 23, 11, 67], ⟨157, true, (5717/31250)⟩⟩, ⟨.polynomial 60, [80, 60, 28], ⟨124, true, (316119/500000)⟩⟩, ⟨.polynomial 27, [18, 3, 13], ⟨45, true, (507769/1000000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (507769/1000000)⟩, ⟨124, true, (316119/500000)⟩, ⟨157, true, (5717/31250)⟩, ⟨269, true, (47263/250000)⟩, ⟨57, true, (131783/1000000)⟩, ⟨145, true, (258927/1000000)⟩, ⟨56, true, (112003/1000000)⟩, ⟨149, true, (65843/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨45, true, (507769/1000000)⟩, ⟨124, true, (316119/500000)⟩, ⟨157, true, (5717/31250)⟩, ⟨269, true, (47263/250000)⟩, ⟨57, true, (131783/1000000)⟩, ⟨145, true, (258927/1000000)⟩, ⟨56, true, (112003/1000000)⟩, ⟨149, true, (65843/250000)⟩, ⟨129, true, (185099/500000)⟩, ⟨279, true, (151647/1000000)⟩, ⟨59, true, (6637/40000)⟩, ⟨479, true, (81503/500000)⟩, ⟨457, true, (67829/500000)⟩, ⟨169, true, (87827/500000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨156, true, (178551/1000000)⟩, ⟨47, true, (30041/125000)⟩, ⟨46, true, (69303/250000)⟩, ⟨29, true, (49747/250000)⟩, ⟨14, true, (90071/125000)⟩, ⟨567, false, (119359/500000)⟩, ⟨247, true, (228647/1000000)⟩, ⟨679, true, (154581/1000000)⟩, ⟨79, true, (202753/1000000)⟩, ⟨67, true, (60359/500000)⟩, ⟨567, true, (59701/500000)⟩, ⟨46, false, (180037/500000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨67, false, (153139/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 21, 22, 30, 34, 37, 39, 40, 41, 42, 48, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [34, 16, 38], ⟨17, false, (419661/1000000)⟩⟩, ⟨.polynomial 73, [27, 42, 30], ⟨49, false, (52129/62500)⟩⟩, ⟨.polynomial 61, [18, 25, 13], ⟨49, true, (606087/1000000)⟩⟩, ⟨.polynomial 31, [9, 45, 18], ⟨15, true, (191777/500000)⟩⟩, ⟨.polynomial 32, [46, 28, 18], ⟨17, true, (338287/1000000)⟩⟩, ⟨.polynomial 33, [47, 46, 18], ⟨19, true, (180827/500000)⟩⟩, ⟨.polynomial 34, [27, 15, 17], ⟨249, true, (5433/10000)⟩⟩, ⟨.polynomial 63, [19, 44, 32], ⟨456, true, (17403/50000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (17403/50000)⟩, ⟨249, true, (5433/10000)⟩, ⟨19, true, (180827/500000)⟩, ⟨17, true, (338287/1000000)⟩, ⟨15, true, (191777/500000)⟩, ⟨49, true, (606087/1000000)⟩, ⟨49, false, (52129/62500)⟩, ⟨17, false, (419661/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [46, 45, 22], ⟨146, true, (310569/1000000)⟩⟩, ⟨.polynomial 64, [0, 38, 36], ⟨149, false, (125957/250000)⟩⟩, ⟨.polynomial 65, [47, 21, 32], ⟨469, true, (410587/1000000)⟩⟩, ⟨.polynomial 36, [39, 31], ⟨56, false, (24969/125000)⟩⟩, ⟨.polynomial 38, [6, 11], ⟨179, true, (106647/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [47, 4, 55, 30, 47], ⟨46, false, (17471/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [48, 5, 56, 31, 24, 53, 50], ⟨569, true, (123077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, true⟩, [49, 6, 57, 32, 9, 22], ⟨169, true, (45423/250000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (45423/250000)⟩, ⟨569, true, (123077/1000000)⟩, ⟨46, false, (17471/50000)⟩, ⟨179, true, (106647/500000)⟩, ⟨56, false, (24969/125000)⟩, ⟨469, true, (410587/1000000)⟩, ⟨149, false, (125957/250000)⟩, ⟨146, true, (310569/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [50, 54, 11, 32, 16, 21], ⟨457, true, (72677/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 55, 12, 33, 27, 56, 53], ⟨579, true, (51003/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,4, false⟩, [51, 2, 59, 60, 37, 15], ⟨46, true, (4448/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,5, false⟩, [52, 3, 60, 61, 15, 29], ⟨56, true, (58953/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [53, 4, 61, 62, 64, 21, 13], ⟨246, true, (343963/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,1, true⟩, [54, 5, 62, 63, 55, 28], ⟨146, false, (373323/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [55, 6, 63, 64, 26, 24, 4], ⟨567, true, (8241/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [55, 6, 63, 44, 66, 4, 3], ⟨67, true, (127087/1000000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (127087/1000000)⟩, ⟨567, true, (8241/62500)⟩, ⟨146, false, (373323/1000000)⟩, ⟨246, true, (343963/1000000)⟩, ⟨56, true, (58953/500000)⟩, ⟨46, true, (4448/15625)⟩, ⟨579, true, (51003/500000)⟩, ⟨457, true, (72677/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [56, 7, 64, 45, 42, 21, 34], ⟨79, true, (29027/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [57, 8, 65, 46, 28, 14, 10], ⟨679, true, (87863/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [4, 40, 63, 64, 45, 7], ⟨47, true, (250419/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,6, false⟩, [5, 41, 64, 65, 13, 69], ⟨67, false, (76081/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,9, false⟩, [6, 42, 65, 66, 26, 22, 69], ⟨79, false, (1221/4000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 43, 66, 67, 30, 8], ⟨247, true, (48637/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [8, 44, 67, 68, 35, 22], ⟨457, true, (18901/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [9, 45, 68, 69, 38, 20], ⟨479, true, (41973/250000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (41973/250000)⟩, ⟨457, true, (18901/125000)⟩, ⟨247, true, (48637/200000)⟩, ⟨79, false, (1221/4000)⟩, ⟨67, false, (76081/500000)⟩, ⟨47, true, (250419/1000000)⟩, ⟨679, true, (87863/500000)⟩, ⟨79, true, (29027/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨479, true, (41973/250000)⟩, ⟨457, true, (18901/125000)⟩, ⟨247, true, (48637/200000)⟩, ⟨79, false, (1221/4000)⟩, ⟨67, false, (76081/500000)⟩, ⟨47, true, (250419/1000000)⟩, ⟨679, true, (87863/500000)⟩, ⟨79, true, (29027/125000)⟩, ⟨67, true, (127087/1000000)⟩, ⟨567, true, (8241/62500)⟩, ⟨146, false, (373323/1000000)⟩, ⟨246, true, (343963/1000000)⟩, ⟨56, true, (58953/500000)⟩, ⟨579, true, (51003/500000)⟩, ⟨169, true, (45423/250000)⟩, ⟨46, false, (17471/50000)⟩, ⟨179, true, (106647/500000)⟩, ⟨56, false, (24969/125000)⟩, ⟨149, false, (125957/250000)⟩, ⟨146, true, (310569/1000000)⟩, ⟨49, false, (52129/62500)⟩, ⟨57, true, (131783/1000000)⟩, ⟨145, true, (258927/1000000)⟩, ⟨129, true, (185099/500000)⟩, ⟨279, true, (151647/1000000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨29, true, (49747/250000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 30, 36, 37, 40, 41, 46, 50, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 25, 36, 37, 10], ⟨167, false, (187323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [11, 26, 37, 38, 19, 28], ⟨179, false, (7861/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [30, 8, 2, 38, 45, 44, 28], ⟨27, true, (131357/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 1,6, false⟩, [31, 9, 3, 39, 22, 17], ⟨167, true, (25211/200000)⟩⟩, ⟨.polynomial 0, [12, 40], ⟨14, true, (726937/1000000)⟩⟩, ⟨.polynomial 74, [10, 26, 6], ⟨45, true, (53341/100000)⟩⟩, ⟨.polynomial 45, [11, 13, 6], ⟨49, true, (650527/1000000)⟩⟩, ⟨.polynomial 46, [48, 15, 3], ⟨17, true, (173071/500000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (173071/500000)⟩, ⟨49, true, (650527/1000000)⟩, ⟨45, true, (53341/100000)⟩, ⟨14, true, (726937/1000000)⟩, ⟨167, true, (25211/200000)⟩, ⟨27, true, (131357/1000000)⟩, ⟨179, false, (7861/25000)⟩, ⟨167, false, (187323/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [49, 48, 22], ⟨19, true, (91923/250000)⟩⟩, ⟨.polynomial 67, [11, 33, 9], ⟨249, true, (140681/250000)⟩⟩, ⟨.polynomial 75, [47, 46, 6], ⟨146, true, (62411/200000)⟩⟩, ⟨.polynomial 48, [47, 11, 17], ⟨469, true, (218309/500000)⟩⟩, ⟨.polynomial 76, [55, 24, 54, 6, 27], ⟨25, true, (39237/200000)⟩⟩, ⟨.polynomial 49, [55, 20, 10, 53, 17], ⟨29, true, (55553/250000)⟩⟩, ⟨.polynomial 6, [9, 54, 7, 55, 46], ⟨46, true, (11823/40000)⟩⟩, ⟨.polynomial 9, [10, 51, 0, 52, 25], ⟨47, true, (127361/500000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (127361/500000)⟩, ⟨46, true, (11823/40000)⟩, ⟨29, true, (55553/250000)⟩, ⟨25, true, (39237/200000)⟩, ⟨469, true, (218309/500000)⟩, ⟨146, true, (62411/200000)⟩, ⟨249, true, (140681/250000)⟩, ⟨19, true, (91923/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 77, [58, 4, 56, 27, 31], ⟨269, true, (41551/200000)⟩⟩, ⟨.polynomial 52, [58, 53, 25, 6, 32], ⟨167, true, (138249/1000000)⟩⟩, ⟨.polynomial 15, [59, 6, 58, 7, 33], ⟨169, true, (199263/1000000)⟩⟩, ⟨.polynomial 53, [40, 35, 11, 32, 22], ⟨157, true, (103877/500000)⟩⟩, ⟨.polynomial 69, [57, 29, 56, 0, 19], ⟨457, true, (33721/200000)⟩⟩, ⟨.polynomial 54, [58, 27, 57, 37, 20], ⟨479, true, (12071/62500)⟩⟩, ⟨.polynomial 78, [13, 35, 29, 57, 20], ⟨59, true, (93981/500000)⟩⟩, ⟨.polynomial 70, [13, 58, 46, 61, 41], ⟨259, true, (34441/200000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (34441/200000)⟩, ⟨59, true, (93981/500000)⟩, ⟨479, true, (12071/62500)⟩, ⟨457, true, (33721/200000)⟩, ⟨157, true, (103877/500000)⟩, ⟨169, true, (199263/1000000)⟩, ⟨167, true, (138249/1000000)⟩, ⟨269, true, (41551/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [63, 17, 37, 67, 0, 8, 58], ⟨279, true, (43751/250000)⟩⟩, ⟨.polynomial 71, [41, 68, 0, 20, 48, 9, 45], ⟨127, true, (19167/62500)⟩⟩, ⟨.polynomial 57, [0, 66, 42, 68, 1, 67, 30], ⟨129, true, (424759/1000000)⟩⟩, ⟨.polynomial 58, [49, 67, 62, 12, 65, 68, 44], ⟨149, true, (150731/500000)⟩⟩, ⟨.polynomial 72, [8, 68, 41, 69, 63, 36, 26], ⟨56, true, (129203/1000000)⟩⟩, ⟨.polynomial 18, [64, 13, 1, 50, 67, 21, 32], ⟨145, true, (313211/1000000)⟩⟩, ⟨.polynomial 22, [17, 67, 69, 25, 27, 0, 60], ⟨57, true, (144887/1000000)⟩⟩, ⟨.polynomial 25, [26, 44, 3, 0, 22, 10, 51], ⟨157, true, (539/2500)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (539/2500)⟩, ⟨57, true, (144887/1000000)⟩, ⟨145, true, (313211/1000000)⟩, ⟨56, true, (129203/1000000)⟩, ⟨149, true, (150731/500000)⟩, ⟨129, true, (424759/1000000)⟩, ⟨127, true, (19167/62500)⟩, ⟨279, true, (43751/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨157, true, (539/2500)⟩, ⟨57, true, (144887/1000000)⟩, ⟨145, true, (313211/1000000)⟩, ⟨56, true, (129203/1000000)⟩, ⟨149, true, (150731/500000)⟩, ⟨129, true, (424759/1000000)⟩, ⟨59, true, (93981/500000)⟩, ⟨479, true, (12071/62500)⟩, ⟨457, true, (33721/200000)⟩, ⟨169, true, (199263/1000000)⟩, ⟨167, true, (138249/1000000)⟩, ⟨269, true, (41551/200000)⟩, ⟨47, true, (127361/500000)⟩, ⟨46, true, (11823/40000)⟩, ⟨29, true, (55553/250000)⟩, ⟨146, true, (62411/200000)⟩, ⟨14, true, (726937/1000000)⟩, ⟨247, true, (48637/200000)⟩, ⟨79, false, (1221/4000)⟩, ⟨679, true, (87863/500000)⟩, ⟨79, true, (29027/125000)⟩, ⟨67, true, (127087/1000000)⟩, ⟨579, true, (51003/500000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 27, 34, 35, 38, 39, 40, 45, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [36, 22, 9, 1, 35, 0, 27], ⟨567, true, (33691/250000)⟩⟩, ⟨.polynomial 80, [2, 10, 23, 37, 7, 11, 19], ⟨156, true, (210787/1000000)⟩⟩, ⟨.polynomial 27, [14, 3, 10], ⟨45, true, (284107/500000)⟩⟩, ⟨.polynomial 28, [31, 39, 18], ⟨46, false, (173967/500000)⟩⟩, ⟨.polynomial 28, [32, 17, 40], ⟨146, false, (182207/500000)⟩⟩, ⟨.polynomial 29, [33, 17, 37], ⟨17, false, (405267/1000000)⟩⟩, ⟨.polynomial 73, [2, 41, 30], ⟨49, false, (205481/250000)⟩⟩, ⟨.polynomial 61, [19, 27, 14], ⟨49, true, (340037/500000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (340037/500000)⟩, ⟨49, false, (205481/250000)⟩, ⟨17, false, (405267/1000000)⟩, ⟨146, false, (182207/500000)⟩, ⟨46, false, (173967/500000)⟩, ⟨45, true, (284107/500000)⟩, ⟨156, true, (210787/1000000)⟩, ⟨567, true, (33691/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [11, 44, 6], ⟨15, true, (43299/100000)⟩⟩, ⟨.polynomial 32, [45, 30, 19], ⟨17, true, (5599/15625)⟩⟩, ⟨.polynomial 33, [46, 45, 19], ⟨19, true, (385263/1000000)⟩⟩, ⟨.polynomial 63, [19, 42, 10], ⟨456, true, (396369/1000000)⟩⟩, ⟨.polynomial 35, [44, 43, 22], ⟨146, true, (324249/1000000)⟩⟩, ⟨.polynomial 65, [44, 20, 32], ⟨469, true, (230931/500000)⟩⟩, ⟨.polynomial 38, [3, 8], ⟨179, true, (116319/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [43, 2, 51, 28, 43], ⟨46, false, (16787/50000)⟩⟩]
def state30 : List Endpoint := [⟨46, false, (16787/50000)⟩, ⟨179, true, (116319/500000)⟩, ⟨469, true, (230931/500000)⟩, ⟨146, true, (324249/1000000)⟩, ⟨456, true, (396369/1000000)⟩, ⟨19, true, (385263/1000000)⟩, ⟨17, true, (5599/15625)⟩, ⟨15, true, (43299/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [44, 3, 52, 29, 22, 49, 46], ⟨569, true, (33473/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, true⟩, [45, 4, 53, 30, 6, 21], ⟨169, true, (203133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [46, 50, 8, 30, 15, 20], ⟨457, true, (44033/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 51, 9, 31, 25, 52, 49], ⟨579, true, (13091/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,4, false⟩, [47, 2, 55, 56, 36, 12], ⟨46, true, (60383/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,5, false⟩, [48, 3, 56, 57, 12, 27], ⟨56, true, (133243/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [49, 4, 57, 58, 23, 22, 2], ⟨567, true, (7367/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [49, 4, 57, 40, 60, 2, 1], ⟨67, true, (135341/1000000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (135341/1000000)⟩, ⟨567, true, (7367/50000)⟩, ⟨56, true, (133243/1000000)⟩, ⟨46, true, (60383/200000)⟩, ⟨579, true, (13091/125000)⟩, ⟨457, true, (44033/250000)⟩, ⟨169, true, (203133/1000000)⟩, ⟨569, true, (33473/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [50, 5, 58, 41, 38, 16, 30], ⟨79, true, (32879/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [51, 6, 59, 42, 36, 11, 8], ⟨679, true, (196951/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [21, 36, 57, 58, 42, 5], ⟨47, true, (262567/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [22, 37, 58, 59, 56, 18, 5], ⟨57, false, (96657/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,6, false⟩, [23, 38, 59, 60, 12, 64], ⟨67, false, (70321/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,9, false⟩, [24, 39, 60, 61, 22, 18, 64], ⟨79, false, (280353/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [25, 40, 61, 62, 55, 35, 41], ⟨279, false, (33463/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [26, 41, 62, 63, 33, 19], ⟨457, true, (181087/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (181087/1000000)⟩, ⟨279, false, (33463/125000)⟩, ⟨79, false, (280353/1000000)⟩, ⟨67, false, (70321/500000)⟩, ⟨57, false, (96657/500000)⟩, ⟨47, true, (262567/1000000)⟩, ⟨679, true, (196951/1000000)⟩, ⟨79, true, (32879/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨457, true, (181087/1000000)⟩, ⟨279, false, (33463/125000)⟩, ⟨79, false, (280353/1000000)⟩, ⟨67, false, (70321/500000)⟩, ⟨57, false, (96657/500000)⟩, ⟨47, true, (262567/1000000)⟩, ⟨679, true, (196951/1000000)⟩, ⟨79, true, (32879/125000)⟩, ⟨67, true, (135341/1000000)⟩, ⟨567, true, (7367/50000)⟩, ⟨579, true, (13091/125000)⟩, ⟨169, true, (203133/1000000)⟩, ⟨569, true, (33473/250000)⟩, ⟨46, false, (16787/50000)⟩, ⟨179, true, (116319/500000)⟩, ⟨469, true, (230931/500000)⟩, ⟨146, true, (324249/1000000)⟩, ⟨146, false, (182207/500000)⟩, ⟨149, true, (150731/500000)⟩, ⟨167, true, (138249/1000000)⟩, ⟨29, true, (55553/250000)⟩, ⟨169, false, (247407/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 27, 36, 42, 46, 55, 56, 58, 59, 60, 63, 64, 66, 67, 68, 69, 70] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [17, 19, 26, 27, 18, 15], ⟨479, true, (194803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [23, 7, 0, 27, 33, 32, 21], ⟨27, true, (1377/10000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 1,6, false⟩, [24, 8, 1, 28, 18, 13], ⟨167, true, (2919/20000)⟩⟩, ⟨.polynomial 0, [11, 29], ⟨14, true, (735191/1000000)⟩⟩, ⟨.polynomial 81, [29, 9, 31], ⟨17, false, (198711/500000)⟩⟩, ⟨.polynomial 45, [10, 12, 4], ⟨49, true, (360201/500000)⟩⟩, ⟨.polynomial 46, [36, 14, 3], ⟨17, true, (374291/1000000)⟩⟩, ⟨.polynomial 46, [2, 37, 15], ⟨167, false, (169081/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, false, (169081/1000000)⟩, ⟨17, true, (374291/1000000)⟩, ⟨49, true, (360201/500000)⟩, ⟨17, false, (198711/500000)⟩, ⟨14, true, (735191/1000000)⟩, ⟨167, true, (2919/20000)⟩, ⟨27, true, (1377/10000)⟩, ⟨479, true, (194803/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 3, [8, 34, 17], ⟨456, true, (421427/1000000)⟩⟩, ⟨.polynomial 75, [36, 35, 6], ⟨146, true, (6639/20000)⟩⟩, ⟨.polynomial 6, [6, 39, 4, 40, 34], ⟨46, true, (15617/50000)⟩⟩, ⟨.polynomial 7, [41, 18, 4, 40, 35], ⟨67, true, (34189/250000)⟩⟩, ⟨.polynomial 82, [1, 24, 41, 3, 34], ⟨56, true, (142881/1000000)⟩⟩, ⟨.polynomial 52, [43, 39, 1, 3, 5], ⟨46, true, (7991/25000)⟩⟩, ⟨.polynomial 52, [44, 40, 2, 4, 27], ⟨167, true, (160973/1000000)⟩⟩, ⟨.polynomial 83, [2, 0, 45, 24, 18], ⟨156, true, (65241/250000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (65241/250000)⟩, ⟨167, true, (160973/1000000)⟩, ⟨46, true, (7991/25000)⟩, ⟨56, true, (142881/1000000)⟩, ⟨67, true, (34189/250000)⟩, ⟨46, true, (15617/50000)⟩, ⟨146, true, (6639/20000)⟩, ⟨456, true, (421427/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 84, [46, 28, 45, 0, 37], ⟨56, true, (5937/40000)⟩⟩, ⟨.polynomial 85, [15, 27, 24, 45, 18], ⟨57, true, (72623/500000)⟩⟩, ⟨.polynomial 85, [16, 28, 25, 46, 22], ⟨279, true, (201139/1000000)⟩⟩, ⟨.polynomial 86, [17, 33, 12, 0, 21], ⟨127, true, (191399/500000)⟩⟩, ⟨.polynomial 87, [18, 26, 8, 1, 22], ⟨267, true, (194851/1000000)⟩⟩, ⟨.polynomial 53, [3, 35, 14, 31, 23], ⟨157, true, (32543/125000)⟩⟩, ⟨.polynomial 88, [4, 28, 10, 32, 24], ⟨567, true, (153123/1000000)⟩⟩, ⟨.polynomial 89, [3, 49, 2, 50, 15], ⟨247, true, (12709/40000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (12709/40000)⟩, ⟨567, true, (153123/1000000)⟩, ⟨157, true, (32543/125000)⟩, ⟨267, true, (194851/1000000)⟩, ⟨127, true, (191399/500000)⟩, ⟨279, true, (201139/1000000)⟩, ⟨57, true, (72623/500000)⟩, ⟨56, true, (5937/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨247, true, (12709/40000)⟩, ⟨567, true, (153123/1000000)⟩, ⟨157, true, (32543/125000)⟩, ⟨56, true, (5937/40000)⟩, ⟨46, true, (7991/25000)⟩, ⟨167, false, (169081/1000000)⟩, ⟨67, false, (70321/500000)⟩, ⟨245, false, (69/100)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 7, 10, 16, 27, 47, 50, 51, 52, 55] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [9, 1, 8, 2, 5], ⟨457, true, (11371/50000)⟩⟩, ⟨.polynomial 90, [0, 12, 11, 5, 1, 4, 7], ⟨245, true, (174263/250000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (174263/250000)⟩, ⟨457, true, (11371/50000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact false_of_endpoints (index := areaIndex (2,4,5))
    (l := 0) (u := 9) (low := (174263/250000)) (high := (69/100))
    hstate36 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpmm
