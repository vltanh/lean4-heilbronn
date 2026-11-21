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

/-! The scalar contradiction of the HA/EF route Rmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmpmp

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

def facts : List SFact := [Bracket.fact (0,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (5,6,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb23 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (5,6,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 5, .hull 6, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf23 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb24 := (Bracket.fact (0,5,7) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (41418991531/189818750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-41418991531/189818750000))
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
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 6
def clause : Clause := [[(1,[19]), (-1,[16]), (-1,[169]), (-1,[69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(1,[56, 169]), (-1,[16, 569]), (-1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(-1,[125, 69]), (-1,[159, 26]), (1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (-1,[168, 29]), (1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (-1,[568, 12]), (1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 2 5 1 7
def clause : Clause := [[(1,[125, 347]), (-1,[157, 234]), (-1,[127, 345]), (-1,[257, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 9 2 3 1 6
def clause : Clause := [[(1,[123, 569]), (-1,[136, 259]), (-1,[126, 359]), (-1,[236, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 2 5 7
def clause : Clause := [[(1,[25, 179]), (-1,[257, 19]), (-1,[57, 129]), (-1,[27, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (-1,[125, 69]), (1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (1,[256, 157]), (-1,[257, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (-1,[126, 568]), (1,[268, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (-1,[56]), (1,[26]), (1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(1,[26]), (-1,[69]), (-1,[29]), (1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(1,[15]), (-1,[19]), (-1,[59]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,1,8)
def clause : Clause := [[(-1,[123]), (1,[128]), (1,[238]), (-1,[138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [[(1,[235, 128]), (-1,[123, 258]), (-1,[238, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,5,1,6,8⟩
def clause : Clause := [[(1,[125, 268]), (-1,[256, 128]), (-1,[258, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(1,[256, 578]), (-1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (1,[79]), (-1,[59]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (-1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (1,[256, 457]), (-1,[257, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(1,[256, 579]), (-1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 5 0 1 7 8
def clause : Clause := [[(-1,[17, 258]), (-1,[178, 25]), (1,[78, 125]), (-1,[18, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (1,[247, 137]), (-1,[127, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(-1,[247, 567]), (-1,[257, 467]), (1,[267, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(-1,[237, 567]), (-1,[257, 367]), (1,[267, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (1,[267, 579]), (-1,[279, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 6 2 3 4 7
def clause : Clause := [[(-1,[234, 167]), (-1,[347, 126]), (-1,[247, 136]), (1,[237, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 1 6 2 3 7 9
def clause : Clause := [[(-1,[237, 169]), (-1,[379, 126]), (-1,[279, 136]), (1,[239, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 1 7 2 3 4 9
def clause : Clause := [[(-1,[234, 179]), (-1,[349, 127]), (1,[249, 137]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(-1,[345]), (-1,[359]), (1,[349]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(1,[13, 167]), (-1,[16, 137]), (-1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(1,[123, 167]), (-1,[126, 137]), (-1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(1,[124, 167]), (-1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [[(-1,[26, 569]), (1,[56, 269]), (-1,[69, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(1,[36, 167]), (-1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (-1,[126, 567]), (1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 5 2 3 6 7
def clause : Clause := [[(-1,[236, 57]), (-1,[367, 25]), (1,[267, 35]), (-1,[237, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(-1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(-1,[134, 67]), (-1,[147, 36]), (1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 2 3 0 4 5 1
def clause : Clause := [[(-1,[45, 123]), (1,[145, 23]), (-1,[15, 234]), (1,[14, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [[(1,[145, 237]), (-1,[157, 234]), (-1,[147, 235]), (-1,[457, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(1,[137, 259]), (-1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 2 6 3 5 7 9
def clause : Clause := [[(-1,[357, 269]), (-1,[579, 236]), (-1,[379, 256]), (1,[359, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(-1,[36, 279]), (-1,[369, 27]), (-1,[69, 237]), (1,[39, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [[(-1,[46, 279]), (-1,[469, 27]), (-1,[69, 247]), (1,[49, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 2 7 0 1 6 9
def clause : Clause := [[(-1,[16, 279]), (-1,[169, 27]), (-1,[69, 127]), (1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (1,[159, 347]), (-1,[149, 357]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(1,[23, 157]), (-1,[123, 57]), (-1,[13, 257]), (1,[12, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 6 9 2 3 1 7
def clause : Clause := [[(-1,[123, 679]), (-1,[137, 269]), (1,[127, 369]), (-1,[237, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(1,[237]), (1,[279]), (-1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(1,[267]), (-1,[279]), (-1,[269]), (1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C90.terms (by
      have h := p.upper_area.2
      norm_num [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 67, 64], ⟨169, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [81, 66, 80, 69, 18], ⟨29, true, (131047/1000000)⟩⟩, ⟨.polynomial 2, [65, 59, 64, 62, 13], ⟨235, true, (6239/50000)⟩⟩, ⟨.polynomial 3, [65, 51, 64, 52, 5], ⟨234, true, (48577/500000)⟩⟩, ⟨.polynomial 4, [80, 41, 77, 52, 10], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 5, [54, 42, 53, 44, 11], ⟨148, true, (14253/100000)⟩⟩, ⟨.polynomial 6, [77, 61, 76, 63, 30], ⟨157, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [86, 40, 72, 64, 14], ⟨15, true, (351427/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (351427/1000000)⟩, ⟨157, true, (131143/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨234, true, (48577/500000)⟩, ⟨235, true, (6239/50000)⟩, ⟨29, true, (131047/1000000)⟩, ⟨169, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [87, 41, 73, 65, 25], ⟨129, true, (153241/500000)⟩⟩, ⟨.polynomial 8, [68, 51, 62, 58, 22], ⟨146, true, (130489/1000000)⟩⟩, ⟨.polynomial 9, [67, 52, 63, 56, 23], ⟨156, true, (172429/1000000)⟩⟩, ⟨.polynomial 10, [78, 41, 75, 0, 10], ⟨56, true, (49887/500000)⟩⟩, ⟨.polynomial 11, [74, 0, 54, 92, 65, 87, 29], ⟨236, true, (4879/31250)⟩⟩, ⟨.polynomial 12, [49, 82, 48, 5, 7, 83, 33], ⟨178, true, (104181/1000000)⟩⟩, ⟨.polynomial 13, [71, 78, 47, 92, 68, 81, 21], ⟨56, true, (172239/1000000)⟩⟩, ⟨.polynomial 14, [48, 92, 6, 84, 69, 81, 24], ⟨89, true, (204923/1000000)⟩⟩]
def state1 : List Endpoint := [⟨89, true, (204923/1000000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨178, true, (104181/1000000)⟩, ⟨236, true, (4879/31250)⟩, ⟨56, true, (49887/500000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (130489/1000000)⟩, ⟨129, true, (153241/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 0, 42, 14, 67, 80, 31], ⟨268, true, (131959/1000000)⟩⟩, ⟨.polynomial 16, [92, 70, 62, 96, 2, 79, 26], ⟨36, true, (18357/125000)⟩⟩, ⟨.polynomial 17, [3, 69, 49, 97, 87, 71, 27], ⟨68, true, (119081/1000000)⟩⟩, ⟨.polynomial 18, [12, 15, 71, 69, 74, 68, 28], ⟨347, true, (105189/1000000)⟩⟩, ⟨.polynomial 19, [77, 68, 54, 16, 71, 70, 25], ⟨258, true, (1151/8000)⟩⟩, ⟨.polynomial 20, [101, 57, 76, 93, 91, 80, 22], ⟨27, true, (173647/1000000)⟩⟩, ⟨.polynomial 21, [78, 58, 54, 81, 77, 12, 23], ⟨267, true, (18613/125000)⟩⟩, ⟨.polynomial 22, [98, 59, 15, 3, 97, 61, 27], ⟨47, true, (63989/500000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (63989/500000)⟩, ⟨267, true, (18613/125000)⟩, ⟨27, true, (173647/1000000)⟩, ⟨258, true, (1151/8000)⟩, ⟨347, true, (105189/1000000)⟩, ⟨68, true, (119081/1000000)⟩, ⟨36, true, (18357/125000)⟩, ⟨268, true, (131959/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [66, 78, 77, 67, 11, 57, 37], ⟨569, true, (25157/250000)⟩⟩, ⟨.polynomial 24, [80, 90, 95, 16, 3, 58, 49], ⟨179, true, (102317/1000000)⟩⟩, ⟨.polynomial 25, [106, 51, 83, 90, 105, 1, 43], ⟨269, true, (75643/500000)⟩⟩, ⟨.polynomial 26, [102, 13, 19, 68, 101, 56, 31], ⟨78, true, (16231/125000)⟩⟩, ⟨.polynomial 27, [25, 2, 85, 68, 90, 56, 32], ⟨279, true, (23561/200000)⟩⟩, ⟨.polynomial 28, [7, 99, 84], ⟨25, true, (359647/1000000)⟩⟩, ⟨.polynomial 29, [6, 100, 68], ⟨45, true, (156989/500000)⟩⟩, ⟨.polynomial 30, [16, 98, 20], ⟨15, true, (109417/250000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (109417/250000)⟩, ⟨45, true, (156989/500000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨279, true, (23561/200000)⟩, ⟨78, true, (16231/125000)⟩, ⟨269, true, (75643/500000)⟩, ⟨179, true, (102317/1000000)⟩, ⟨569, true, (25157/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨15, true, (109417/250000)⟩, ⟨45, true, (156989/500000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨279, true, (23561/200000)⟩, ⟨78, true, (16231/125000)⟩, ⟨269, true, (75643/500000)⟩, ⟨267, true, (18613/125000)⟩, ⟨27, true, (173647/1000000)⟩, ⟨258, true, (1151/8000)⟩, ⟨68, true, (119081/1000000)⟩, ⟨36, true, (18357/125000)⟩, ⟨268, true, (131959/1000000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨178, true, (104181/1000000)⟩, ⟨236, true, (4879/31250)⟩, ⟨156, true, (172429/1000000)⟩, ⟨157, true, (131143/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨234, true, (48577/500000)⟩, ⟨235, true, (6239/50000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 68, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 99, 102, 107, 108, 109, 110, 111, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [73, 4, 49], ⟨58, true, (39481/125000)⟩⟩, ⟨.polynomial 32, [73, 10, 47], ⟨18, true, (305081/1000000)⟩⟩, ⟨.polynomial 33, [16, 66, 58], ⟨123, true, (21383/62500)⟩⟩, ⟨.polynomial 34, [32, 67, 18], ⟨256, false, (573901/1000000)⟩⟩, ⟨.polynomial 35, [69, 7, 52], ⟨259, true, (60761/200000)⟩⟩, ⟨.polynomial 36, [69, 11, 52], ⟨127, true, (41863/125000)⟩⟩, ⟨.polynomial 37, [70, 17, 52], ⟨128, true, (317959/1000000)⟩⟩, ⟨.polynomial 38, [71, 12, 52], ⟨129, true, (168643/500000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (168643/500000)⟩, ⟨128, true, (317959/1000000)⟩, ⟨127, true, (41863/125000)⟩, ⟨259, true, (60761/200000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨123, true, (21383/62500)⟩, ⟨18, true, (305081/1000000)⟩, ⟨58, true, (39481/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [62, 60, 24], ⟨145, true, (317143/1000000)⟩⟩, ⟨.polynomial 40, [9], ⟨13, true, (109417/250000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (682857/1000000)⟩⟩, ⟨.polynomial 42, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 43, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 45, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 46, [], ⟨12, false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (109417/250000)⟩, ⟨145, true, (317143/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [60, 81, 89, 23, 16, 82], ⟨157, true, (152529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [61, 82, 90, 24, 88, 9, 68], ⟨179, true, (30199/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [60, 74, 90, 28, 6, 2], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [56, 34, 91, 31, 98, 39, 16], ⟨236, true, (162493/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [55, 65, 90, 92, 22, 86, 15], ⟨256, true, (79903/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [56, 66, 91, 93, 28, 15, 24], ⟨267, true, (44093/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 3,4, false⟩, [57, 67, 92, 94, 97, 84, 82], ⟨346, true, (280067/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 3,5, false⟩, [58, 68, 93, 95, 97, 82, 80], ⟨356, true, (386577/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (386577/1000000)⟩, ⟨346, true, (280067/1000000)⟩, ⟨267, true, (44093/250000)⟩, ⟨256, true, (79903/200000)⟩, ⟨236, true, (162493/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (30199/200000)⟩, ⟨157, true, (152529/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [59, 69, 94, 96, 97, 7, 72], ⟨567, true, (105773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 81, 89, 5, 20, 82, 76], ⟨569, true, (74457/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [55, 41, 90, 5, 46, 23], ⟨236, true, (44169/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [56, 42, 91, 6, 35, 20], ⟨268, true, (20911/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, true⟩, [57, 43, 92, 7, 23, 55], ⟨269, false, (179949/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [58, 44, 93, 8, 96, 82, 46], ⟨468, true, (4663/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [59, 45, 94, 9, 59], ⟨156, false, (69363/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 14, 25, 96, 50, 94, 93], ⟨347, true, (72929/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (72929/500000)⟩, ⟨156, false, (69363/200000)⟩, ⟨468, true, (4663/40000)⟩, ⟨269, false, (179949/500000)⟩, ⟨268, true, (20911/125000)⟩, ⟨236, true, (44169/250000)⟩, ⟨569, true, (74457/500000)⟩, ⟨567, true, (105773/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [61, 15, 26, 97, 99, 85, 49], ⟨478, true, (12311/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,1, false⟩, [29, 8, 11, 98, 99, 48], ⟨157, true, (155849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 82, 89, 92, 24, 34, 105], ⟨17, true, (318193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [59, 83, 90, 93, 32, 101, 27], ⟨127, true, (381941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [60, 84, 91, 94, 92, 51, 81], ⟨167, true, (10281/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 3, 89, 91, 112, 111, 27], ⟨37, true, (69959/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 4, 90, 92, 56, 37, 36], ⟨78, true, (2774/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 5, 91, 93, 16, 15, 95], ⟨367, true, (6067/31250)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (6067/31250)⟩, ⟨78, true, (2774/15625)⟩, ⟨37, true, (69959/200000)⟩, ⟨167, true, (10281/100000)⟩, ⟨127, true, (381941/1000000)⟩, ⟨17, true, (318193/1000000)⟩, ⟨157, true, (155849/1000000)⟩, ⟨478, true, (12311/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (6067/31250)⟩, ⟨78, true, (2774/15625)⟩, ⟨37, true, (69959/200000)⟩, ⟨167, true, (10281/100000)⟩, ⟨127, true, (381941/1000000)⟩, ⟨17, true, (318193/1000000)⟩, ⟨157, true, (155849/1000000)⟩, ⟨478, true, (12311/125000)⟩, ⟨347, true, (72929/500000)⟩, ⟨156, false, (69363/200000)⟩, ⟨468, true, (4663/40000)⟩, ⟨269, false, (179949/500000)⟩, ⟨268, true, (20911/125000)⟩, ⟨236, true, (44169/250000)⟩, ⟨569, true, (74457/500000)⟩, ⟨567, true, (105773/1000000)⟩, ⟨256, true, (79903/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (30199/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (109417/250000)⟩, ⟨259, true, (60761/200000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (109417/250000)⟩, ⟨45, true, (156989/500000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨178, true, (104181/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨234, true, (48577/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 35, 36, 40, 41, 42, 52, 53, 55, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [36, 6, 64, 66, 21, 20], ⟨579, false, (103757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 7, 65, 67, 11, 63, 60], ⟨678, true, (32643/250000)⟩⟩, ⟨.polynomial 47, [17, 5], ⟨125, true, (715433/1000000)⟩⟩, ⟨.polynomial 48, [5, 85, 72], ⟨35, true, (107159/200000)⟩⟩, ⟨.polynomial 49, [86, 5, 65], ⟨58, true, (22721/62500)⟩⟩, ⟨.polynomial 50, [18, 79, 73], ⟨123, true, (90669/250000)⟩⟩, ⟨.polynomial 51, [80, 18, 65], ⟨128, true, (44161/125000)⟩⟩, ⟨.polynomial 52, [73, 71, 13], ⟨145, true, (341849/1000000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (341849/1000000)⟩, ⟨128, true, (44161/125000)⟩, ⟨123, true, (90669/250000)⟩, ⟨58, true, (22721/62500)⟩, ⟨35, true, (107159/200000)⟩, ⟨125, true, (715433/1000000)⟩, ⟨678, true, (32643/250000)⟩, ⟨579, false, (103757/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [14, 69, 40], ⟨158, true, (35303/100000)⟩⟩, ⟨.polynomial 54, [24, 70, 7], ⟨568, true, (65869/200000)⟩⟩, ⟨.polynomial 55, [6, 91, 35, 41, 61], ⟨36, true, (94859/500000)⟩⟩, ⟨.polynomial 2, [45, 8, 5, 88, 56], ⟨235, true, (145783/1000000)⟩⟩, ⟨.polynomial 3, [6, 83, 90, 84, 49], ⟨234, true, (6777/62500)⟩⟩, ⟨.polynomial 4, [96, 78, 42, 84, 53], ⟨48, true, (118021/1000000)⟩⟩, ⟨.polynomial 5, [86, 79, 85, 6, 54], ⟨148, true, (77479/500000)⟩⟩, ⟨.polynomial 56, [12, 30, 90, 48, 42], ⟨157, true, (799/5000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (799/5000)⟩, ⟨148, true, (77479/500000)⟩, ⟨48, true, (118021/1000000)⟩, ⟨234, true, (6777/62500)⟩, ⟨235, true, (145783/1000000)⟩, ⟨36, true, (94859/500000)⟩, ⟨568, true, (65869/200000)⟩, ⟨158, true, (35303/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [41, 8, 44, 88, 55], ⟨14, true, (391317/1000000)⟩⟩, ⟨.polynomial 58, [42, 81, 22, 89, 70], ⟨137, true, (240757/1000000)⟩⟩, ⟨.polynomial 59, [12, 10, 15, 90, 57], ⟨124, true, (125521/250000)⟩⟩, ⟨.polynomial 8, [0, 87, 93, 91, 66], ⟨146, true, (66503/500000)⟩⟩, ⟨.polynomial 9, [17, 88, 94, 90, 67], ⟨156, true, (175449/1000000)⟩⟩, ⟨.polynomial 60, [37, 80, 95, 11, 30], ⟨268, true, (195447/1000000)⟩⟩, ⟨.polynomial 11, [16, 53, 90, 52, 96, 18, 73], ⟨236, true, (110413/500000)⟩⟩, ⟨.polynomial 12, [87, 18, 30, 51, 8, 105, 77], ⟨178, true, (26471/200000)⟩⟩]
def state11 : List Endpoint := [⟨178, true, (26471/200000)⟩, ⟨236, true, (110413/500000)⟩, ⟨268, true, (195447/1000000)⟩, ⟨156, true, (175449/1000000)⟩, ⟨146, true, (66503/500000)⟩, ⟨124, true, (125521/250000)⟩, ⟨137, true, (240757/1000000)⟩, ⟨14, true, (391317/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [21, 103, 87, 109, 50, 105, 65], ⟨56, true, (17971/100000)⟩⟩, ⟨.polynomial 17, [0, 18, 15, 111, 20, 99, 68], ⟨68, true, (4763/31250)⟩⟩, ⟨.polynomial 61, [99, 100, 18, 3, 98, 42, 65], ⟨246, true, (300617/1000000)⟩⟩, ⟨.polynomial 19, [24, 98, 18, 14, 20, 100, 51], ⟨258, true, (13587/62500)⟩⟩, ⟨.polynomial 20, [58, 92, 103, 11, 110, 9, 64], ⟨27, true, (104387/500000)⟩⟩, ⟨.polynomial 22, [25, 93, 57, 37, 54, 95, 68], ⟨47, true, (176121/1000000)⟩⟩, ⟨.polynomial 62, [17, 14, 102, 105, 24, 96, 75], ⟨357, true, (105129/1000000)⟩⟩, ⟨.polynomial 25, [61, 89, 28, 110, 117, 45, 82], ⟨269, true, (86237/500000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (86237/500000)⟩, ⟨357, true, (105129/1000000)⟩, ⟨47, true, (176121/1000000)⟩, ⟨27, true, (104387/500000)⟩, ⟨258, true, (13587/62500)⟩, ⟨246, true, (300617/1000000)⟩, ⟨68, true, (4763/31250)⟩, ⟨56, true, (17971/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨269, true, (86237/500000)⟩, ⟨357, true, (105129/1000000)⟩, ⟨47, true, (176121/1000000)⟩, ⟨27, true, (104387/500000)⟩, ⟨258, true, (13587/62500)⟩, ⟨246, true, (300617/1000000)⟩, ⟨68, true, (4763/31250)⟩, ⟨56, true, (17971/100000)⟩, ⟨178, true, (26471/200000)⟩, ⟨236, true, (110413/500000)⟩, ⟨268, true, (195447/1000000)⟩, ⟨156, true, (175449/1000000)⟩, ⟨146, true, (66503/500000)⟩, ⟨137, true, (240757/1000000)⟩, ⟨157, true, (799/5000)⟩, ⟨148, true, (77479/500000)⟩, ⟨48, true, (118021/1000000)⟩, ⟨234, true, (6777/62500)⟩, ⟨235, true, (145783/1000000)⟩, ⟨36, true, (94859/500000)⟩, ⟨568, true, (65869/200000)⟩, ⟨123, true, (90669/250000)⟩, ⟨58, true, (22721/62500)⟩, ⟨125, true, (715433/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨367, true, (6067/31250)⟩, ⟨37, true, (69959/200000)⟩, ⟨167, true, (10281/100000)⟩, ⟨127, true, (381941/1000000)⟩, ⟨347, true, (72929/500000)⟩, ⟨269, false, (179949/500000)⟩, ⟨567, true, (105773/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (30199/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 29, 31, 32, 34, 35, 36, 40, 43, 47, 49, 50, 51, 52, 53, 54, 55, 59, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [18, 33, 23, 69, 21, 64, 43], ⟨279, true, (69753/500000)⟩⟩, ⟨.polynomial 63, [33, 8, 40], ⟨25, false, (121621/200000)⟩⟩, ⟨.polynomial 28, [5, 84, 78], ⟨25, true, (197387/500000)⟩⟩, ⟨.polynomial 28, [1, 85, 79], ⟨27, false, (84421/200000)⟩⟩, ⟨.polynomial 64, [36, 83, 34], ⟨29, false, (120203/250000)⟩⟩, ⟨.polynomial 65, [31, 87, 6], ⟨35, true, (136981/250000)⟩⟩, ⟨.polynomial 29, [8, 88, 74], ⟨45, true, (362121/1000000)⟩⟩, ⟨.polynomial 30, [14, 88, 18], ⟨15, true, (448159/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (448159/1000000)⟩, ⟨45, true, (362121/1000000)⟩, ⟨35, true, (136981/250000)⟩, ⟨29, false, (120203/250000)⟩, ⟨27, false, (84421/200000)⟩, ⟨25, true, (197387/500000)⟩, ⟨25, false, (121621/200000)⟩, ⟨279, true, (69753/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [63, 88, 43], ⟨59, false, (62999/100000)⟩⟩, ⟨.polynomial 32, [90, 15, 72], ⟨18, true, (21151/62500)⟩⟩, ⟨.polynomial 33, [19, 85, 80], ⟨123, true, (203413/500000)⟩⟩, ⟨.polynomial 67, [0, 48, 57], ⟨138, false, (21297/31250)⟩⟩, ⟨.polynomial 68, [17, 87, 24], ⟨124, true, (526623/1000000)⟩⟩, ⟨.polynomial 34, [60, 88, 24], ⟨256, false, (570881/1000000)⟩⟩, ⟨.polynomial 69, [61, 90, 28], ⟨127, false, (58653/100000)⟩⟩, ⟨.polynomial 35, [91, 14, 79], ⟨259, true, (162753/500000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (162753/500000)⟩, ⟨127, false, (58653/100000)⟩, ⟨256, false, (570881/1000000)⟩, ⟨124, true, (526623/1000000)⟩, ⟨138, false, (21297/31250)⟩, ⟨123, true, (203413/500000)⟩, ⟨18, true, (21151/62500)⟩, ⟨59, false, (62999/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [91, 26, 79], ⟨128, true, (381447/1000000)⟩⟩, ⟨.polynomial 38, [92, 17, 79], ⟨129, true, (179237/500000)⟩⟩, ⟨.polynomial 70, [19, 43, 49], ⟨356, true, (202523/500000)⟩⟩, ⟨.polynomial 71, [20, 88, 83], ⟨359, true, (291129/1000000)⟩⟩, ⟨.polynomial 39, [88, 86, 34], ⟨145, true, (1729/5000)⟩⟩, ⟨.polynomial 72, [10, 6], ⟨237, true, (6943/40000)⟩⟩, ⟨.polynomial 73, [2, 58], ⟨349, true, (220267/1000000)⟩⟩, ⟨.polynomial 40, [15], ⟨13, true, (448159/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (448159/1000000)⟩, ⟨349, true, (220267/1000000)⟩, ⟨237, true, (6943/40000)⟩, ⟨145, true, (1729/5000)⟩, ⟨359, true, (291129/1000000)⟩, ⟨356, true, (202523/500000)⟩, ⟨129, true, (179237/500000)⟩, ⟨128, true, (381447/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [3], ⟨134, false, (3271/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [23, 101, 107, 28, 109, 79], ⟨78, false, (29709/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [24, 102, 108, 29, 20, 44], ⟨357, true, (106091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [25, 103, 109, 30, 19, 50], ⟨157, true, (5561/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [26, 104, 110, 31, 108, 10, 93], ⟨179, true, (32409/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [89, 99, 110, 48, 31, 58, 95], ⟨467, true, (701/6250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [83, 92, 109, 111, 27, 53, 14], ⟨256, true, (424039/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [84, 93, 110, 112, 34, 59, 30], ⟨267, true, (206391/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (206391/1000000)⟩, ⟨256, true, (424039/1000000)⟩, ⟨467, true, (701/6250)⟩, ⟨179, true, (32409/200000)⟩, ⟨157, true, (5561/31250)⟩, ⟨357, true, (106091/1000000)⟩, ⟨78, false, (29709/50000)⟩, ⟨134, false, (3271/5000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 3,4, false⟩, [85, 94, 111, 113, 115, 105, 9], ⟨346, true, (56249/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [86, 95, 112, 114, 115, 5, 97], ⟨567, true, (27807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [85, 104, 109, 43, 21, 107], ⟨146, true, (8529/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [86, 105, 110, 44, 19, 15, 100], ⟨569, true, (153681/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [83, 47, 111, 5, 54, 25], ⟨236, true, (110843/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [84, 48, 112, 6, 41, 20], ⟨268, true, (216799/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [85, 49, 113, 7, 115, 105, 53], ⟨468, true, (124301/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [86, 11, 67, 115, 86], ⟨127, false, (284189/500000)⟩⟩]
def state17 : List Endpoint := [⟨127, false, (284189/500000)⟩, ⟨468, true, (124301/1000000)⟩, ⟨268, true, (216799/1000000)⟩, ⟨236, true, (110843/500000)⟩, ⟨569, true, (153681/1000000)⟩, ⟨146, true, (8529/62500)⟩, ⟨567, true, (27807/250000)⟩, ⟨346, true, (56249/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [87, 12, 68, 116, 57, 114, 113], ⟨347, true, (152231/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [27, 7, 9, 117, 36, 32, 120], ⟨79, false, (241573/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [28, 8, 10, 118, 46, 62], ⟨578, true, (12001/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [3, 70, 11, 118, 88, 42], ⟨269, false, (11077/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [87, 16, 57, 17, 116, 111, 59], ⟨478, true, (100499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [87, 109, 114, 18, 34, 68, 27], ⟨127, true, (408533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [88, 110, 115, 19, 116, 57, 108], ⟨167, true, (103183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [88, 19, 113, 115, 130, 41, 23], ⟨37, true, (44323/125000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (44323/125000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨127, true, (408533/1000000)⟩, ⟨478, true, (100499/1000000)⟩, ⟨269, false, (11077/31250)⟩, ⟨578, true, (12001/125000)⟩, ⟨79, false, (241573/500000)⟩, ⟨347, true, (152231/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (44323/125000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨127, true, (408533/1000000)⟩, ⟨478, true, (100499/1000000)⟩, ⟨269, false, (11077/31250)⟩, ⟨578, true, (12001/125000)⟩, ⟨79, false, (241573/500000)⟩, ⟨347, true, (152231/1000000)⟩, ⟨468, true, (124301/1000000)⟩, ⟨268, true, (216799/1000000)⟩, ⟨236, true, (110843/500000)⟩, ⟨569, true, (153681/1000000)⟩, ⟨146, true, (8529/62500)⟩, ⟨567, true, (27807/250000)⟩, ⟨346, true, (56249/200000)⟩, ⟨256, true, (424039/1000000)⟩, ⟨467, true, (701/6250)⟩, ⟨179, true, (32409/200000)⟩, ⟨157, true, (5561/31250)⟩, ⟨357, true, (106091/1000000)⟩, ⟨78, false, (29709/50000)⟩, ⟨134, false, (3271/5000)⟩, ⟨13, true, (448159/1000000)⟩, ⟨237, true, (6943/40000)⟩, ⟨356, true, (202523/500000)⟩, ⟨259, true, (162753/500000)⟩, ⟨256, false, (570881/1000000)⟩, ⟨138, false, (21297/31250)⟩, ⟨18, true, (21151/62500)⟩, ⟨15, true, (448159/1000000)⟩, ⟨45, true, (362121/1000000)⟩, ⟨27, false, (84421/200000)⟩, ⟨25, true, (197387/500000)⟩, ⟨25, false, (121621/200000)⟩, ⟨258, true, (13587/62500)⟩, ⟨246, true, (300617/1000000)⟩, ⟨56, true, (17971/100000)⟩, ⟨178, true, (26471/200000)⟩, ⟨148, true, (77479/500000)⟩, ⟨48, true, (118021/1000000)⟩, ⟨568, true, (65869/200000)⟩, ⟨58, true, (22721/62500)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 32, 34, 36, 38, 40, 41, 44, 45, 46, 52, 53, 55, 56, 63, 64, 68, 70, 72, 80, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 18, 73, 75, 39, 41, 28], ⟨78, true, (195647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 19, 74, 76, 15, 25, 78], ⟨367, true, (41001/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 20, 75, 77, 10, 42, 72], ⟨678, true, (142357/1000000)⟩⟩, ⟨.polynomial 47, [16, 4], ⟨125, true, (721261/1000000)⟩⟩, ⟨.polynomial 48, [4, 92, 23], ⟨35, true, (22147/40000)⟩⟩, ⟨.polynomial 49, [93, 4, 10], ⟨58, true, (76931/200000)⟩⟩, ⟨.polynomial 50, [16, 88, 83], ⟨123, true, (203843/500000)⟩⟩, ⟨.polynomial 74, [42, 89, 19], ⟨124, true, (530081/1000000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (530081/1000000)⟩, ⟨123, true, (203843/500000)⟩, ⟨58, true, (76931/200000)⟩, ⟨35, true, (22147/40000)⟩, ⟨125, true, (721261/1000000)⟩, ⟨678, true, (142357/1000000)⟩, ⟨367, true, (41001/200000)⟩, ⟨78, true, (195647/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [90, 17, 78], ⟨128, true, (402799/1000000)⟩⟩, ⟨.polynomial 52, [84, 82, 27], ⟨145, true, (22747/62500)⟩⟩, ⟨.polynomial 75, [85, 26, 23], ⟨456, true, (79097/250000)⟩⟩, ⟨.polynomial 53, [29, 16, 48], ⟨158, true, (81263/200000)⟩⟩, ⟨.polynomial 54, [25, 17, 9], ⟨568, true, (349593/1000000)⟩⟩, ⟨.polynomial 76, [6, 47, 97, 9, 67], ⟨235, true, (185511/1000000)⟩⟩, ⟨.polynomial 77, [29, 5, 48, 96, 69], ⟨268, true, (113793/500000)⟩⟩, ⟨.polynomial 3, [8, 94, 99, 95, 42], ⟨234, true, (57963/500000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (57963/500000)⟩, ⟨268, true, (113793/500000)⟩, ⟨235, true, (185511/1000000)⟩, ⟨568, true, (349593/1000000)⟩, ⟨158, true, (81263/200000)⟩, ⟨456, true, (79097/250000)⟩, ⟨145, true, (22747/62500)⟩, ⟨128, true, (402799/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [9, 95, 100, 96, 76], ⟨138, true, (23941/200000)⟩⟩, ⟨.polynomial 78, [98, 0, 96, 95, 38], ⟨358, true, (12237/125000)⟩⟩, ⟨.polynomial 4, [107, 92, 48, 97, 70], ⟨48, true, (6377/50000)⟩⟩, ⟨.polynomial 79, [3, 57, 11, 98, 40], ⟨248, true, (51407/500000)⟩⟩, ⟨.polynomial 5, [100, 94, 99, 10, 72], ⟨148, true, (4979/31250)⟩⟩, ⟨.polynomial 6, [50, 104, 109, 17, 54], ⟨157, true, (44711/250000)⟩⟩, ⟨.polynomial 80, [105, 9, 56, 35, 48], ⟨578, true, (49653/500000)⟩⟩, ⟨.polynomial 57, [45, 13, 52, 103, 74], ⟨14, true, (205999/500000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (205999/500000)⟩, ⟨578, true, (49653/500000)⟩, ⟨157, true, (44711/250000)⟩, ⟨148, true, (4979/31250)⟩, ⟨248, true, (51407/500000)⟩, ⟨48, true, (6377/50000)⟩, ⟨358, true, (12237/125000)⟩, ⟨138, true, (23941/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [17, 14, 20, 104, 75], ⟨124, true, (532857/1000000)⟩⟩, ⟨.polynomial 59, [18, 15, 21, 105, 82], ⟨135, true, (532857/1000000)⟩⟩, ⟨.polynomial 8, [1, 103, 108, 106, 85], ⟨146, true, (137343/1000000)⟩⟩, ⟨.polynomial 81, [20, 100, 29, 107, 84], ⟨137, true, (249189/1000000)⟩⟩, ⟨.polynomial 9, [24, 105, 110, 2, 87], ⟨156, true, (176719/1000000)⟩⟩, ⟨.polynomial 82, [29, 112, 117, 52, 60], ⟨357, true, (58183/500000)⟩⟩, ⟨.polynomial 11, [23, 66, 107, 62, 112, 25, 93], ⟨236, true, (15291/62500)⟩⟩, ⟨.polynomial 12, [104, 25, 34, 60, 10, 119, 97], ⟨178, true, (69297/500000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (69297/500000)⟩, ⟨236, true, (15291/62500)⟩, ⟨357, true, (58183/500000)⟩, ⟨156, true, (176719/1000000)⟩, ⟨137, true, (249189/1000000)⟩, ⟨146, true, (137343/1000000)⟩, ⟨135, true, (532857/1000000)⟩, ⟨124, true, (532857/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [28, 117, 104, 122, 57, 119, 85], ⟨56, true, (92079/500000)⟩⟩, ⟨.polynomial 83, [63, 115, 22, 124, 0, 8, 88], ⟨46, true, (38419/200000)⟩⟩, ⟨.polynomial 17, [1, 25, 21, 125, 28, 116, 89], ⟨68, true, (33947/200000)⟩⟩, ⟨.polynomial 61, [116, 117, 25, 4, 115, 50, 86], ⟨246, true, (328443/1000000)⟩⟩, ⟨.polynomial 19, [32, 115, 24, 20, 27, 117, 57], ⟨258, true, (250577/1000000)⟩⟩, ⟨.polynomial 20, [69, 110, 120, 13, 125, 12, 86], ⟨27, true, (223199/1000000)⟩⟩, ⟨.polynomial 22, [33, 111, 67, 45, 60, 113, 89], ⟨47, true, (23017/125000)⟩⟩, ⟨.polynomial 84, [25, 112, 35, 46, 32, 114, 90], ⟨247, true, (18821/100000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (18821/100000)⟩, ⟨47, true, (23017/125000)⟩, ⟨27, true, (223199/1000000)⟩, ⟨258, true, (250577/1000000)⟩, ⟨246, true, (328443/1000000)⟩, ⟨68, true, (33947/200000)⟩, ⟨46, true, (38419/200000)⟩, ⟨56, true, (92079/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨247, true, (18821/100000)⟩, ⟨47, true, (23017/125000)⟩, ⟨27, true, (223199/1000000)⟩, ⟨258, true, (250577/1000000)⟩, ⟨246, true, (328443/1000000)⟩, ⟨68, true, (33947/200000)⟩, ⟨46, true, (38419/200000)⟩, ⟨56, true, (92079/500000)⟩, ⟨178, true, (69297/500000)⟩, ⟨236, true, (15291/62500)⟩, ⟨357, true, (58183/500000)⟩, ⟨156, true, (176719/1000000)⟩, ⟨137, true, (249189/1000000)⟩, ⟨146, true, (137343/1000000)⟩, ⟨578, true, (49653/500000)⟩, ⟨157, true, (44711/250000)⟩, ⟨148, true, (4979/31250)⟩, ⟨248, true, (51407/500000)⟩, ⟨48, true, (6377/50000)⟩, ⟨358, true, (12237/125000)⟩, ⟨234, true, (57963/500000)⟩, ⟨268, true, (113793/500000)⟩, ⟨235, true, (185511/1000000)⟩, ⟨123, true, (203843/500000)⟩, ⟨125, true, (721261/1000000)⟩, ⟨678, true, (142357/1000000)⟩, ⟨367, true, (41001/200000)⟩, ⟨78, true, (195647/1000000)⟩, ⟨37, true, (44323/125000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨127, true, (408533/1000000)⟩, ⟨269, false, (11077/31250)⟩, ⟨79, false, (241573/500000)⟩, ⟨347, true, (152231/1000000)⟩, ⟨569, true, (153681/1000000)⟩, ⟨567, true, (27807/250000)⟩, ⟨179, true, (32409/200000)⟩, ⟨78, false, (29709/50000)⟩, ⟨256, false, (570881/1000000)⟩, ⟨25, true, (197387/500000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 24, 25, 26, 33, 36, 37, 38, 39, 40, 41, 42, 44, 46, 47, 51, 53, 57, 60, 66, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [39, 65, 24, 80, 85, 34, 59], ⟨269, true, (178917/1000000)⟩⟩, ⟨.polynomial 27, [23, 37, 25, 73, 24, 68, 50], ⟨279, true, (154083/1000000)⟩⟩, ⟨.polynomial 85, [47, 41, 66], ⟨235, false, (730721/1000000)⟩⟩, ⟨.polynomial 63, [44, 10, 41], ⟨25, false, (600637/1000000)⟩⟩, ⟨.polynomial 28, [6, 87, 82], ⟨25, true, (409199/1000000)⟩⟩, ⟨.polynomial 28, [1, 88, 83], ⟨27, false, (414637/1000000)⟩⟩, ⟨.polynomial 64, [47, 86, 37], ⟨29, false, (237689/500000)⟩⟩, ⟨.polynomial 65, [35, 90, 17], ⟨35, true, (11279/20000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (11279/20000)⟩, ⟨29, false, (237689/500000)⟩, ⟨27, false, (414637/1000000)⟩, ⟨25, true, (409199/1000000)⟩, ⟨25, false, (600637/1000000)⟩, ⟨235, false, (730721/1000000)⟩, ⟨279, true, (154083/1000000)⟩, ⟨269, true, (178917/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [9, 91, 79], ⟨45, true, (46267/125000)⟩⟩, ⟨.polynomial 30, [16, 91, 20], ⟨15, true, (453877/1000000)⟩⟩, ⟨.polynomial 31, [93, 37, 24], ⟨58, true, (387953/1000000)⟩⟩, ⟨.polynomial 86, [94, 43, 51], ⟨59, false, (29883/50000)⟩⟩, ⟨.polynomial 32, [94, 17, 78], ⟨18, true, (71147/200000)⟩⟩, ⟨.polynomial 33, [22, 90, 86], ⟨123, true, (6729/15625)⟩⟩, ⟨.polynomial 67, [0, 58, 65], ⟨138, false, (328837/500000)⟩⟩, ⟨.polynomial 68, [19, 92, 28], ⟨124, true, (279393/500000)⟩⟩]
def state25 : List Endpoint := [⟨124, true, (279393/500000)⟩, ⟨138, false, (328837/500000)⟩, ⟨123, true, (6729/15625)⟩, ⟨18, true, (71147/200000)⟩, ⟨59, false, (29883/50000)⟩, ⟨58, true, (387953/1000000)⟩, ⟨15, true, (453877/1000000)⟩, ⟨45, true, (46267/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 69, [68, 94, 31], ⟨127, false, (283743/500000)⟩⟩, ⟨.polynomial 35, [95, 15, 84], ⟨259, true, (340083/1000000)⟩⟩, ⟨.polynomial 37, [95, 39, 84], ⟨128, true, (206793/500000)⟩⟩, ⟨.polynomial 38, [96, 18, 84], ⟨129, true, (364917/1000000)⟩⟩, ⟨.polynomial 87, [30, 32, 35], ⟨135, true, (544399/1000000)⟩⟩, ⟨.polynomial 70, [31, 47, 56], ⟨356, true, (432599/1000000)⟩⟩, ⟨.polynomial 71, [32, 94, 89], ⟨359, true, (151183/500000)⟩⟩, ⟨.polynomial 39, [94, 92, 38], ⟨145, true, (91211/250000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (91211/250000)⟩, ⟨359, true, (151183/500000)⟩, ⟨356, true, (432599/1000000)⟩, ⟨135, true, (544399/1000000)⟩, ⟨129, true, (364917/1000000)⟩, ⟨128, true, (206793/500000)⟩, ⟨259, true, (340083/1000000)⟩, ⟨127, false, (283743/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 88, [59, 38, 49], ⟨568, true, (352891/1000000)⟩⟩, ⟨.polynomial 89, [27, 62], ⟨28, true, (2339/25000)⟩⟩, ⟨.polynomial 72, [12, 9], ⟨237, true, (191759/1000000)⟩⟩, ⟨.polynomial 40, [17], ⟨13, true, (453877/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (158789/250000)⟩⟩, ⟨.polynomial 90, [8], ⟨345, false, (455601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [26, 108, 113, 32, 4, 88], ⟨78, false, (590583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [27, 109, 114, 33, 21, 55], ⟨157, true, (181953/1000000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (181953/1000000)⟩, ⟨78, false, (590583/1000000)⟩, ⟨345, false, (455601/1000000)⟩, ⟨134, false, (158789/250000)⟩, ⟨13, true, (453877/1000000)⟩, ⟨237, true, (191759/1000000)⟩, ⟨28, true, (2339/25000)⟩, ⟨568, true, (352891/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [28, 110, 115, 34, 113, 12, 100], ⟨179, true, (163901/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [90, 98, 113, 115, 28, 57, 15], ⟨256, true, (218353/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [91, 99, 114, 116, 36, 64, 32], ⟨267, true, (223513/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [92, 100, 115, 117, 118, 3, 102], ⟨567, true, (112087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [92, 109, 113, 45, 20, 111], ⟨146, true, (35249/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [93, 110, 114, 46, 37, 70, 106], ⟨467, true, (57381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [94, 111, 115, 47, 62, 17], ⟨156, true, (35669/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [95, 112, 116, 48, 21, 16, 107], ⟨569, true, (78659/500000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (78659/500000)⟩, ⟨156, true, (35669/200000)⟩, ⟨467, true, (57381/500000)⟩, ⟨146, true, (35249/250000)⟩, ⟨567, true, (112087/1000000)⟩, ⟨267, true, (223513/1000000)⟩, ⟨256, true, (218353/500000)⟩, ⟨179, true, (163901/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨569, true, (78659/500000)⟩, ⟨156, true, (35669/200000)⟩, ⟨467, true, (57381/500000)⟩, ⟨146, true, (35249/250000)⟩, ⟨567, true, (112087/1000000)⟩, ⟨267, true, (223513/1000000)⟩, ⟨256, true, (218353/500000)⟩, ⟨179, true, (163901/1000000)⟩, ⟨157, true, (181953/1000000)⟩, ⟨78, false, (590583/1000000)⟩, ⟨345, false, (455601/1000000)⟩, ⟨134, false, (158789/250000)⟩, ⟨13, true, (453877/1000000)⟩, ⟨237, true, (191759/1000000)⟩, ⟨568, true, (352891/1000000)⟩, ⟨356, true, (432599/1000000)⟩, ⟨129, true, (364917/1000000)⟩, ⟨128, true, (206793/500000)⟩, ⟨259, true, (340083/1000000)⟩, ⟨138, false, (328837/500000)⟩, ⟨123, true, (6729/15625)⟩, ⟨18, true, (71147/200000)⟩, ⟨59, false, (29883/50000)⟩, ⟨58, true, (387953/1000000)⟩, ⟨45, true, (46267/125000)⟩, ⟨35, true, (11279/20000)⟩, ⟨29, false, (237689/500000)⟩, ⟨27, false, (414637/1000000)⟩, ⟨25, true, (409199/1000000)⟩, ⟨25, false, (600637/1000000)⟩, ⟨235, false, (730721/1000000)⟩, ⟨279, true, (154083/1000000)⟩, ⟨269, true, (178917/1000000)⟩, ⟨258, true, (250577/1000000)⟩, ⟨246, true, (328443/1000000)⟩, ⟨46, true, (38419/200000)⟩, ⟨56, true, (92079/500000)⟩, ⟨178, true, (69297/500000)⟩, ⟨357, true, (58183/500000)⟩, ⟨137, true, (249189/1000000)⟩, ⟨148, true, (4979/31250)⟩, ⟨248, true, (51407/500000)⟩, ⟨48, true, (6377/50000)⟩, ⟨358, true, (12237/125000)⟩, ⟨234, true, (57963/500000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨127, true, (408533/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 46, 47, 48, 50, 52, 56, 57, 58, 59, 60, 69, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [59, 1, 83, 6, 28, 90], ⟨26, true, (2929/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [60, 2, 84, 7, 60], ⟨256, false, (113597/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [61, 3, 85, 8, 35, 19], ⟨268, true, (121477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [62, 4, 86, 9, 47, 85, 84], ⟨346, true, (28633/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [63, 5, 87, 10, 45, 80, 44], ⟨468, true, (32399/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [64, 6, 88, 11, 64], ⟨156, false, (38703/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [65, 14, 52, 90, 65], ⟨127, false, (564377/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 15, 53, 91, 51, 89, 88], ⟨347, true, (6229/40000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (6229/40000)⟩, ⟨127, false, (564377/1000000)⟩, ⟨156, false, (38703/125000)⟩, ⟨468, true, (32399/250000)⟩, ⟨346, true, (28633/100000)⟩, ⟨268, true, (121477/500000)⟩, ⟨256, false, (113597/200000)⟩, ⟨26, true, (2929/31250)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [67, 16, 54, 92, 49, 84, 48], ⟨478, true, (25619/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [7, 13, 14, 93, 35, 31, 95], ⟨79, false, (460443/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [8, 14, 15, 94, 30, 66, 89], ⟨137, false, (229899/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [9, 15, 16, 95, 44, 25], ⟨578, true, (10723/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [5, 57, 17, 95, 69, 43], ⟨269, false, (175057/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [6, 58, 18, 96, 29, 20], ⟨169, true, (23431/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 87, 92, 52, 93, 15, 0], ⟨167, true, (25913/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 23, 90, 92, 104, 40, 27], ⟨37, true, (358207/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (358207/1000000)⟩, ⟨167, true, (25913/250000)⟩, ⟨169, true, (23431/250000)⟩, ⟨269, false, (175057/500000)⟩, ⟨578, true, (10723/100000)⟩, ⟨137, false, (229899/500000)⟩, ⟨79, false, (460443/1000000)⟩, ⟨478, true, (25619/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 24, 91, 93, 58, 39, 37], ⟨78, true, (52237/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [71, 25, 92, 94, 13, 32, 96], ⟨367, true, (106301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 26, 93, 95, 13, 32, 90], ⟨678, true, (14823/100000)⟩⟩, ⟨.polynomial 47, [23, 4], ⟨125, true, (722589/1000000)⟩⟩, ⟨.polynomial 48, [4, 108, 58], ⟨35, true, (567573/1000000)⟩⟩, ⟨.polynomial 91, [56, 108, 24], ⟨14, true, (426091/1000000)⟩⟩, ⟨.polynomial 92, [58, 109, 23], ⟨15, true, (455503/1000000)⟩⟩, ⟨.polynomial 49, [111, 6, 11], ⟨58, true, (204589/500000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (204589/500000)⟩, ⟨15, true, (455503/1000000)⟩, ⟨14, true, (426091/1000000)⟩, ⟨35, true, (567573/1000000)⟩, ⟨125, true, (722589/1000000)⟩, ⟨678, true, (14823/100000)⟩, ⟨367, true, (106301/500000)⟩, ⟨78, true, (52237/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 74, [58, 107, 27], ⟨124, true, (562439/1000000)⟩⟩, ⟨.polynomial 93, [108, 30, 10], ⟨127, true, (84033/200000)⟩⟩, ⟨.polynomial 51, [109, 23, 98], ⟨128, true, (214477/500000)⟩⟩, ⟨.polynomial 94, [110, 59, 13], ⟨129, true, (365641/1000000)⟩⟩, ⟨.polynomial 95, [66, 67, 36], ⟨135, true, (136877/250000)⟩⟩, ⟨.polynomial 96, [67, 11, 33], ⟨356, true, (88211/200000)⟩⟩, ⟨.polynomial 52, [107, 105, 38], ⟨145, true, (367953/1000000)⟩⟩, ⟨.polynomial 75, [108, 33, 35], ⟨456, true, (319849/1000000)⟩⟩]
def state32 : List Endpoint := [⟨456, true, (319849/1000000)⟩, ⟨145, true, (367953/1000000)⟩, ⟨356, true, (88211/200000)⟩, ⟨135, true, (136877/250000)⟩, ⟨129, true, (365641/1000000)⟩, ⟨128, true, (214477/500000)⟩, ⟨127, true, (84033/200000)⟩, ⟨124, true, (562439/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [40, 20, 69], ⟨158, true, (427777/1000000)⟩⟩, ⟨.polynomial 54, [37, 21, 14], ⟨568, true, (367547/1000000)⟩⟩, ⟨.polynomial 76, [54, 67, 119, 14, 92], ⟨235, true, (104317/500000)⟩⟩, ⟨.polynomial 77, [41, 8, 68, 118, 94], ⟨268, true, (5019/20000)⟩⟩, ⟨.polynomial 3, [56, 116, 121, 117, 55], ⟨234, true, (61687/500000)⟩⟩, ⟨.polynomial 97, [57, 80, 122, 8, 67], ⟨138, true, (127377/1000000)⟩⟩, ⟨.polynomial 78, [120, 0, 118, 9, 49], ⟨358, true, (52467/500000)⟩⟩, ⟨.polynomial 98, [128, 79, 17, 119, 50], ⟨48, true, (133351/1000000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (133351/1000000)⟩, ⟨358, true, (52467/500000)⟩, ⟨138, true, (127377/1000000)⟩, ⟨234, true, (61687/500000)⟩, ⟨268, true, (5019/20000)⟩, ⟨235, true, (104317/500000)⟩, ⟨568, true, (367547/1000000)⟩, ⟨158, true, (427777/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨48, true, (133351/1000000)⟩, ⟨358, true, (52467/500000)⟩, ⟨234, true, (61687/500000)⟩, ⟨268, true, (5019/20000)⟩, ⟨235, true, (104317/500000)⟩, ⟨568, true, (367547/1000000)⟩, ⟨158, true, (427777/1000000)⟩, ⟨456, true, (319849/1000000)⟩, ⟨145, true, (367953/1000000)⟩, ⟨356, true, (88211/200000)⟩, ⟨135, true, (136877/250000)⟩, ⟨129, true, (365641/1000000)⟩, ⟨128, true, (214477/500000)⟩, ⟨127, true, (84033/200000)⟩, ⟨124, true, (562439/1000000)⟩, ⟨58, true, (204589/500000)⟩, ⟨15, true, (455503/1000000)⟩, ⟨14, true, (426091/1000000)⟩, ⟨35, true, (567573/1000000)⟩, ⟨125, true, (722589/1000000)⟩, ⟨678, true, (14823/100000)⟩, ⟨367, true, (106301/500000)⟩, ⟨78, true, (52237/250000)⟩, ⟨37, true, (358207/1000000)⟩, ⟨167, true, (25913/250000)⟩, ⟨269, false, (175057/500000)⟩, ⟨137, false, (229899/500000)⟩, ⟨79, false, (460443/1000000)⟩, ⟨478, true, (25619/250000)⟩, ⟨347, true, (6229/40000)⟩, ⟨127, false, (564377/1000000)⟩, ⟨156, false, (38703/125000)⟩, ⟨256, false, (113597/200000)⟩, ⟨26, true, (2929/31250)⟩, ⟨569, true, (78659/500000)⟩, ⟨567, true, (112087/1000000)⟩, ⟨256, true, (218353/500000)⟩, ⟨179, true, (163901/1000000)⟩, ⟨78, false, (590583/1000000)⟩, ⟨345, false, (455601/1000000)⟩, ⟨134, false, (158789/250000)⟩, ⟨13, true, (453877/1000000)⟩, ⟨237, true, (191759/1000000)⟩, ⟨259, true, (340083/1000000)⟩, ⟨123, true, (6729/15625)⟩, ⟨45, true, (46267/125000)⟩, ⟨27, false, (414637/1000000)⟩, ⟨25, true, (409199/1000000)⟩, ⟨25, false, (600637/1000000)⟩, ⟨258, true, (250577/1000000)⟩, ⟨148, true, (4979/31250)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 38, 39, 40, 44, 46, 47, 49, 50, 51, 52, 53, 58, 60, 64, 67, 68, 69, 73, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [2, 50, 14, 84, 40], ⟨248, true, (1133/10000)⟩⟩, ⟨.polynomial 5, [86, 81, 85, 9, 40], ⟨148, true, (33059/200000)⟩⟩, ⟨.polynomial 6, [18, 90, 94, 21, 50], ⟨157, true, (18241/100000)⟩⟩, ⟨.polynomial 80, [91, 8, 52, 38, 35], ⟨578, true, (10963/100000)⟩⟩, ⟨.polynomial 8, [18, 87, 91, 89, 71], ⟨146, true, (141511/1000000)⟩⟩, ⟨.polynomial 81, [49, 84, 18, 90, 70], ⟨137, true, (25749/100000)⟩⟩, ⟨.polynomial 9, [25, 89, 93, 16, 73], ⟨156, true, (178971/1000000)⟩⟩, ⟨.polynomial 99, [94, 44, 18, 31, 37], ⟨169, true, (1177/12500)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (1177/12500)⟩, ⟨156, true, (178971/1000000)⟩, ⟨137, true, (25749/100000)⟩, ⟨146, true, (141511/1000000)⟩, ⟨578, true, (10963/100000)⟩, ⟨157, true, (18241/100000)⟩, ⟨148, true, (33059/200000)⟩, ⟨248, true, (1133/10000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 100, [44, 91, 95, 17, 39], ⟨236, true, (8239/31250)⟩⟩, ⟨.polynomial 82, [32, 97, 101, 51, 55], ⟨357, true, (123353/1000000)⟩⟩, ⟨.polynomial 12, [89, 25, 38, 26, 8, 102, 83], ⟨178, true, (72539/500000)⟩⟩, ⟨.polynomial 13, [30, 101, 89, 44, 54, 102, 72], ⟨56, true, (93423/500000)⟩⟩, ⟨.polynomial 83, [57, 99, 19, 106, 0, 26, 75], ⟨46, true, (100829/500000)⟩⟩, ⟨.polynomial 17, [1, 25, 18, 107, 28, 100, 76], ⟨68, true, (90777/500000)⟩⟩, ⟨.polynomial 61, [100, 101, 22, 5, 99, 50, 74], ⟨246, true, (343917/1000000)⟩⟩, ⟨.polynomial 19, [34, 99, 21, 17, 27, 101, 55], ⟨258, true, (17019/62500)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (17019/62500)⟩, ⟨246, true, (343917/1000000)⟩, ⟨68, true, (90777/500000)⟩, ⟨46, true, (100829/500000)⟩, ⟨56, true, (93423/500000)⟩, ⟨178, true, (72539/500000)⟩, ⟨357, true, (123353/1000000)⟩, ⟨236, true, (8239/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 20, [63, 95, 104, 33, 108, 30, 74], ⟨27, true, (2911/12500)⟩⟩, ⟨.polynomial 22, [35, 96, 33, 46, 58, 98, 77], ⟨47, true, (47327/250000)⟩⟩, ⟨.polynomial 84, [22, 97, 37, 47, 62, 99, 78], ⟨247, true, (49053/250000)⟩⟩, ⟨.polynomial 101, [21, 16, 105, 32, 23, 98, 45], ⟨245, true, (204003/1000000)⟩⟩, ⟨.polynomial 25, [67, 12, 39, 110, 114, 54, 90], ⟨269, true, (5699/31250)⟩⟩, ⟨.polynomial 27, [25, 58, 40, 103, 65, 98, 81], ⟨279, true, (80689/500000)⟩⟩, ⟨.polynomial 85, [78, 69, 97], ⟨235, false, (89537/125000)⟩⟩, ⟨.polynomial 63, [75, 11, 55], ⟨25, false, (595053/1000000)⟩⟩]
def state36 : List Endpoint := [⟨25, false, (595053/1000000)⟩, ⟨235, false, (89537/125000)⟩, ⟨279, true, (80689/500000)⟩, ⟨269, true, (5699/31250)⟩, ⟨245, true, (204003/1000000)⟩, ⟨247, true, (49053/250000)⟩, ⟨47, true, (47327/250000)⟩, ⟨27, true, (2911/12500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨25, false, (595053/1000000)⟩, ⟨235, false, (89537/125000)⟩, ⟨279, true, (80689/500000)⟩, ⟨269, true, (5699/31250)⟩, ⟨245, true, (204003/1000000)⟩, ⟨247, true, (49053/250000)⟩, ⟨47, true, (47327/250000)⟩, ⟨27, true, (2911/12500)⟩, ⟨258, true, (17019/62500)⟩, ⟨246, true, (343917/1000000)⟩, ⟨68, true, (90777/500000)⟩, ⟨46, true, (100829/500000)⟩, ⟨56, true, (93423/500000)⟩, ⟨178, true, (72539/500000)⟩, ⟨357, true, (123353/1000000)⟩, ⟨236, true, (8239/31250)⟩, ⟨169, true, (1177/12500)⟩, ⟨156, true, (178971/1000000)⟩, ⟨137, true, (25749/100000)⟩, ⟨146, true, (141511/1000000)⟩, ⟨578, true, (10963/100000)⟩, ⟨157, true, (18241/100000)⟩, ⟨148, true, (33059/200000)⟩, ⟨248, true, (1133/10000)⟩, ⟨48, true, (133351/1000000)⟩, ⟨358, true, (52467/500000)⟩, ⟨234, true, (61687/500000)⟩, ⟨268, true, (5019/20000)⟩, ⟨456, true, (319849/1000000)⟩, ⟨127, true, (84033/200000)⟩, ⟨125, true, (722589/1000000)⟩, ⟨678, true, (14823/100000)⟩, ⟨367, true, (106301/500000)⟩, ⟨78, true, (52237/250000)⟩, ⟨37, true, (358207/1000000)⟩, ⟨167, true, (25913/250000)⟩, ⟨269, false, (175057/500000)⟩, ⟨79, false, (460443/1000000)⟩, ⟨347, true, (6229/40000)⟩, ⟨567, true, (112087/1000000)⟩, ⟨78, false, (590583/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 37, 43, 44, 45, 46, 47, 48, 49, 51, 53, 59, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [7, 82, 78], ⟨25, true, (1309/3125)⟩⟩, ⟨.polynomial 28, [1, 83, 79], ⟨27, false, (409053/1000000)⟩⟩, ⟨.polynomial 64, [44, 82, 38], ⟨29, false, (117757/250000)⟩⟩, ⟨.polynomial 65, [37, 85, 17], ⟨35, true, (3591/6250)⟩⟩, ⟨.polynomial 30, [16, 85, 21], ⟨15, true, (458817/1000000)⟩⟩, ⟨.polynomial 31, [87, 38, 25], ⟨58, true, (205789/500000)⟩⟩, ⟨.polynomial 86, [88, 43, 47], ⟨59, false, (574957/1000000)⟩⟩, ⟨.polynomial 32, [88, 17, 73], ⟨18, true, (183777/500000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (183777/500000)⟩, ⟨59, false, (574957/1000000)⟩, ⟨58, true, (205789/500000)⟩, ⟨15, true, (458817/1000000)⟩, ⟨35, true, (3591/6250)⟩, ⟨29, false, (117757/250000)⟩, ⟨27, false, (409053/1000000)⟩, ⟨25, true, (1309/3125)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 102, [89, 88, 24], ⟨19, true, (1751/6250)⟩⟩, ⟨.polynomial 33, [24, 86, 82], ⟨123, true, (28103/62500)⟩⟩, ⟨.polynomial 67, [0, 55, 62], ⟨138, false, (319341/500000)⟩⟩, ⟨.polynomial 68, [20, 88, 30], ⟨124, true, (144607/250000)⟩⟩, ⟨.polynomial 69, [65, 90, 33], ⟨127, false, (7049/12500)⟩⟩, ⟨.polynomial 35, [91, 15, 80], ⟨259, true, (173689/500000)⟩⟩, ⟨.polynomial 37, [91, 41, 80], ⟨128, true, (8739/20000)⟩⟩, ⟨.polynomial 38, [92, 18, 31], ⟨129, true, (46191/125000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (46191/125000)⟩, ⟨128, true, (8739/20000)⟩, ⟨259, true, (173689/500000)⟩, ⟨127, false, (7049/12500)⟩, ⟨124, true, (144607/250000)⟩, ⟨138, false, (319341/500000)⟩, ⟨123, true, (28103/62500)⟩, ⟨19, true, (1751/6250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 87, [30, 34, 37], ⟨135, true, (563253/1000000)⟩⟩, ⟨.polynomial 70, [31, 49, 56], ⟨356, true, (224021/500000)⟩⟩, ⟨.polynomial 71, [32, 90, 85], ⟨359, true, (309353/1000000)⟩⟩, ⟨.polynomial 39, [90, 88, 40], ⟨145, true, (36841/100000)⟩⟩, ⟨.polynomial 103, [41, 40, 33], ⟨158, true, (218559/500000)⟩⟩, ⟨.polynomial 88, [60, 41, 52], ⟨568, true, (369947/1000000)⟩⟩, ⟨.polynomial 89, [29, 62], ⟨28, true, (98437/1000000)⟩⟩, ⟨.polynomial 72, [13, 10], ⟨237, true, (201783/1000000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (201783/1000000)⟩, ⟨28, true, (98437/1000000)⟩, ⟨568, true, (369947/1000000)⟩, ⟨158, true, (218559/500000)⟩, ⟨145, true, (36841/100000)⟩, ⟨359, true, (309353/1000000)⟩, ⟨356, true, (224021/500000)⟩, ⟨135, true, (563253/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [19], ⟨13, true, (458817/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (63159/100000)⟩⟩, ⟨.polynomial 90, [9], ⟨345, false, (436747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [27, 105, 109, 34, 4, 86], ⟨78, false, (293569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [28, 106, 110, 35, 23, 58], ⟨157, true, (577/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [29, 107, 111, 36, 20, 13, 97], ⟨179, true, (165469/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [88, 46, 110, 111, 29, 60, 16], ⟨256, true, (13857/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [89, 47, 111, 112, 38, 60, 33], ⟨267, true, (116221/500000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (116221/500000)⟩, ⟨256, true, (13857/31250)⟩, ⟨179, true, (165469/1000000)⟩, ⟨157, true, (577/3125)⟩, ⟨78, false, (293569/500000)⟩, ⟨345, false, (436747/1000000)⟩, ⟨134, false, (63159/100000)⟩, ⟨13, true, (458817/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [90, 48, 112, 113, 114, 3, 99], ⟨567, true, (14083/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [90, 106, 110, 48, 21, 108], ⟨146, true, (35941/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [91, 107, 111, 49, 39, 72, 103], ⟨467, true, (58191/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [92, 108, 112, 50, 65, 18], ⟨156, true, (181189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [93, 109, 113, 51, 22, 17, 104], ⟨569, true, (159331/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [90, 1, 114, 6, 36, 121], ⟨26, true, (19109/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [91, 2, 115, 7, 91], ⟨256, false, (565141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [92, 3, 116, 8, 47, 24], ⟨268, true, (52203/200000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (52203/200000)⟩, ⟨256, false, (565141/1000000)⟩, ⟨26, true, (19109/200000)⟩, ⟨569, true, (159331/1000000)⟩, ⟨156, true, (181189/1000000)⟩, ⟨467, true, (58191/500000)⟩, ⟨146, true, (35941/250000)⟩, ⟨567, true, (14083/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [93, 4, 117, 9, 66, 116, 115], ⟨346, true, (145813/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [94, 5, 118, 10, 64, 111, 63], ⟨468, true, (16947/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [95, 6, 119, 11, 95], ⟨156, false, (151453/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, false⟩, [96, 7, 120, 12, 95, 22], ⟨168, false, (31809/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [97, 15, 73, 122, 97], ⟨127, false, (56169/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [98, 16, 74, 123, 71, 121, 120], ⟨347, true, (39681/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [99, 17, 75, 124, 69, 116, 68], ⟨478, true, (26369/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [8, 14, 15, 125, 44, 40, 127], ⟨79, false, (444319/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, false, (444319/1000000)⟩, ⟨478, true, (26369/250000)⟩, ⟨347, true, (39681/250000)⟩, ⟨127, false, (56169/100000)⟩, ⟨168, false, (31809/125000)⟩, ⟨156, false, (151453/500000)⟩, ⟨468, true, (16947/125000)⟩, ⟨346, true, (145813/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨79, false, (444319/1000000)⟩, ⟨478, true, (26369/250000)⟩, ⟨347, true, (39681/250000)⟩, ⟨127, false, (56169/100000)⟩, ⟨168, false, (31809/125000)⟩, ⟨156, false, (151453/500000)⟩, ⟨468, true, (16947/125000)⟩, ⟨346, true, (145813/500000)⟩, ⟨268, true, (52203/200000)⟩, ⟨256, false, (565141/1000000)⟩, ⟨26, true, (19109/200000)⟩, ⟨569, true, (159331/1000000)⟩, ⟨156, true, (181189/1000000)⟩, ⟨467, true, (58191/500000)⟩, ⟨146, true, (35941/250000)⟩, ⟨567, true, (14083/125000)⟩, ⟨267, true, (116221/500000)⟩, ⟨256, true, (13857/31250)⟩, ⟨179, true, (165469/1000000)⟩, ⟨157, true, (577/3125)⟩, ⟨78, false, (293569/500000)⟩, ⟨345, false, (436747/1000000)⟩, ⟨134, false, (63159/100000)⟩, ⟨13, true, (458817/1000000)⟩, ⟨237, true, (201783/1000000)⟩, ⟨568, true, (369947/1000000)⟩, ⟨356, true, (224021/500000)⟩, ⟨129, true, (46191/125000)⟩, ⟨128, true, (8739/20000)⟩, ⟨259, true, (173689/500000)⟩, ⟨138, false, (319341/500000)⟩, ⟨123, true, (28103/62500)⟩, ⟨19, true, (1751/6250)⟩, ⟨18, true, (183777/500000)⟩, ⟨58, true, (205789/500000)⟩, ⟨15, true, (458817/1000000)⟩, ⟨35, true, (3591/6250)⟩, ⟨27, false, (409053/1000000)⟩, ⟨25, true, (1309/3125)⟩, ⟨25, false, (595053/1000000)⟩, ⟨235, false, (89537/125000)⟩, ⟨279, true, (80689/500000)⟩, ⟨269, true, (5699/31250)⟩, ⟨245, true, (204003/1000000)⟩, ⟨47, true, (47327/250000)⟩, ⟨258, true, (17019/62500)⟩, ⟨246, true, (343917/1000000)⟩, ⟨46, true, (100829/500000)⟩, ⟨56, true, (93423/500000)⟩, ⟨178, true, (72539/500000)⟩, ⟨357, true, (123353/1000000)⟩, ⟨137, true, (25749/100000)⟩, ⟨148, true, (33059/200000)⟩, ⟨48, true, (133351/1000000)⟩, ⟨358, true, (52467/500000)⟩, ⟨456, true, (319849/1000000)⟩, ⟨167, true, (25913/250000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 59, 60, 61, 62, 66, 70, 72, 73, 76, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [9, 15, 16, 92, 31, 66, 87], ⟨137, false, (22629/50000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [10, 16, 17, 93, 44, 56], ⟨457, true, (93303/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [11, 17, 18, 94, 47, 27], ⟨578, true, (28791/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [12, 18, 19, 95, 32, 14], ⟨579, true, (95471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,8, true⟩, [13, 19, 20, 96, 32, 67, 86], ⟨178, false, (210201/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [8, 61, 21, 96, 72, 46], ⟨269, false, (347347/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [9, 62, 22, 97, 33, 24], ⟨169, true, (23897/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [72, 3, 93, 57, 30, 42, 39], ⟨17, true, (324877/1000000)⟩⟩]
def state43 : List Endpoint := [⟨17, true, (324877/1000000)⟩, ⟨169, true, (23897/250000)⟩, ⟨269, false, (347347/1000000)⟩, ⟨178, false, (210201/500000)⟩, ⟨579, true, (95471/1000000)⟩, ⟨578, true, (28791/250000)⟩, ⟨457, true, (93303/1000000)⟩, ⟨137, false, (22629/50000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [73, 4, 94, 58, 95, 20, 1], ⟨167, true, (26079/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 28, 93, 7, 106, 45, 32], ⟨37, true, (360893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [74, 29, 94, 8, 63, 44, 43], ⟨78, true, (43771/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [75, 30, 95, 9, 18, 37, 98], ⟨367, true, (108929/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [76, 31, 96, 10, 18, 37, 94], ⟨678, true, (76613/500000)⟩⟩, ⟨.polynomial 47, [28, 4], ⟨125, true, (72383/100000)⟩⟩, ⟨.polynomial 48, [4, 110, 64], ⟨35, true, (288623/500000)⟩⟩, ⟨.polynomial 104, [59, 111, 13], ⟨45, true, (375611/1000000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (375611/1000000)⟩, ⟨35, true, (288623/500000)⟩, ⟨125, true, (72383/100000)⟩, ⟨678, true, (76613/500000)⟩, ⟨367, true, (108929/500000)⟩, ⟨78, true, (43771/200000)⟩, ⟨37, true, (360893/1000000)⟩, ⟨167, true, (26079/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 91, [63, 111, 30], ⟨14, true, (219211/500000)⟩⟩, ⟨.polynomial 92, [65, 112, 29], ⟨15, true, (92207/200000)⟩⟩, ⟨.polynomial 49, [114, 7, 15], ⟨58, true, (427019/1000000)⟩⟩, ⟨.polynomial 74, [65, 110, 33], ⟨124, true, (580681/1000000)⟩⟩, ⟨.polynomial 105, [112, 61, 16], ⟨259, true, (349849/1000000)⟩⟩, ⟨.polynomial 93, [112, 37, 12], ⟨127, true, (214879/500000)⟩⟩, ⟨.polynomial 51, [113, 30, 104], ⟨128, true, (89403/200000)⟩⟩, ⟨.polynomial 94, [114, 65, 16], ⟨129, true, (92739/250000)⟩⟩]
def state45 : List Endpoint := [⟨129, true, (92739/250000)⟩, ⟨128, true, (89403/200000)⟩, ⟨127, true, (214879/500000)⟩, ⟨259, true, (349849/1000000)⟩, ⟨124, true, (580681/1000000)⟩, ⟨58, true, (427019/1000000)⟩, ⟨15, true, (92207/200000)⟩, ⟨14, true, (219211/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 95, [74, 75, 43], ⟨135, true, (565483/1000000)⟩⟩, ⟨.polynomial 96, [75, 13, 40], ⟨356, true, (3631/8000)⟩⟩, ⟨.polynomial 52, [24, 110, 45], ⟨145, true, (370943/1000000)⟩⟩, ⟨.polynomial 75, [25, 40, 42], ⟨456, true, (322349/1000000)⟩⟩, ⟨.polynomial 53, [47, 25, 77], ⟨158, true, (222441/500000)⟩⟩, ⟨.polynomial 54, [44, 26, 16], ⟨568, true, (190527/500000)⟩⟩, ⟨.polynomial 76, [61, 75, 123, 16, 98], ⟨235, true, (226081/1000000)⟩⟩, ⟨.polynomial 77, [48, 8, 76, 122, 100], ⟨268, true, (266333/1000000)⟩⟩]
def state46 : List Endpoint := [⟨268, true, (266333/1000000)⟩, ⟨235, true, (226081/1000000)⟩, ⟨568, true, (190527/500000)⟩, ⟨158, true, (222441/500000)⟩, ⟨456, true, (322349/1000000)⟩, ⟨145, true, (370943/1000000)⟩, ⟨356, true, (3631/8000)⟩, ⟨135, true, (565483/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨268, true, (266333/1000000)⟩, ⟨235, true, (226081/1000000)⟩, ⟨568, true, (190527/500000)⟩, ⟨158, true, (222441/500000)⟩, ⟨456, true, (322349/1000000)⟩, ⟨145, true, (370943/1000000)⟩, ⟨356, true, (3631/8000)⟩, ⟨135, true, (565483/1000000)⟩, ⟨129, true, (92739/250000)⟩, ⟨128, true, (89403/200000)⟩, ⟨127, true, (214879/500000)⟩, ⟨259, true, (349849/1000000)⟩, ⟨124, true, (580681/1000000)⟩, ⟨58, true, (427019/1000000)⟩, ⟨15, true, (92207/200000)⟩, ⟨14, true, (219211/500000)⟩, ⟨45, true, (375611/1000000)⟩, ⟨35, true, (288623/500000)⟩, ⟨125, true, (72383/100000)⟩, ⟨678, true, (76613/500000)⟩, ⟨367, true, (108929/500000)⟩, ⟨37, true, (360893/1000000)⟩, ⟨167, true, (26079/250000)⟩, ⟨17, true, (324877/1000000)⟩, ⟨269, false, (347347/1000000)⟩, ⟨178, false, (210201/500000)⟩, ⟨137, false, (22629/50000)⟩, ⟨79, false, (444319/1000000)⟩, ⟨478, true, (26369/250000)⟩, ⟨347, true, (39681/250000)⟩, ⟨127, false, (56169/100000)⟩, ⟨168, false, (31809/125000)⟩, ⟨156, false, (151453/500000)⟩, ⟨256, false, (565141/1000000)⟩, ⟨26, true, (19109/200000)⟩, ⟨569, true, (159331/1000000)⟩, ⟨467, true, (58191/500000)⟩, ⟨567, true, (14083/125000)⟩, ⟨256, true, (13857/31250)⟩, ⟨179, true, (165469/1000000)⟩, ⟨78, false, (293569/500000)⟩, ⟨345, false, (436747/1000000)⟩, ⟨134, false, (63159/100000)⟩, ⟨13, true, (458817/1000000)⟩, ⟨237, true, (201783/1000000)⟩, ⟨138, false, (319341/500000)⟩, ⟨123, true, (28103/62500)⟩, ⟨18, true, (183777/500000)⟩, ⟨27, false, (409053/1000000)⟩, ⟨25, true, (1309/3125)⟩, ⟨25, false, (595053/1000000)⟩, ⟨235, false, (89537/125000)⟩, ⟨258, true, (17019/62500)⟩, ⟨148, true, (33059/200000)⟩, ⟨358, true, (52467/500000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 31, 32, 33, 34, 35, 36, 37, 41, 42, 43, 45, 47, 49, 50, 52, 53, 54, 55, 56, 62, 63, 65, 69, 70, 71, 72, 77, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [46, 86, 91, 87, 45], ⟨234, true, (8113/62500)⟩⟩, ⟨.polynomial 97, [47, 55, 92, 8, 52], ⟨138, true, (13929/100000)⟩⟩, ⟨.polynomial 78, [90, 0, 88, 9, 44], ⟨358, true, (110503/1000000)⟩⟩, ⟨.polynomial 4, [98, 86, 19, 89, 44], ⟨48, true, (140219/1000000)⟩⟩, ⟨.polynomial 79, [3, 57, 16, 90, 46], ⟨248, true, (29869/250000)⟩⟩, ⟨.polynomial 5, [92, 88, 91, 10, 46], ⟨148, true, (43267/250000)⟩⟩, ⟨.polynomial 6, [20, 96, 100, 24, 56], ⟨157, true, (9259/50000)⟩⟩, ⟨.polynomial 106, [25, 90, 59, 12, 68], ⟨245, true, (204793/1000000)⟩⟩]
def state47 : List Endpoint := [⟨245, true, (204793/1000000)⟩, ⟨157, true, (9259/50000)⟩, ⟨148, true, (43267/250000)⟩, ⟨248, true, (29869/250000)⟩, ⟨48, true, (140219/1000000)⟩, ⟨358, true, (110503/1000000)⟩, ⟨138, true, (13929/100000)⟩, ⟨234, true, (8113/62500)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 107, [0, 45, 98, 12, 41], ⟨457, true, (5867/62500)⟩⟩, ⟨.polynomial 80, [99, 11, 61, 46, 42], ⟨578, true, (116991/1000000)⟩⟩, ⟨.polynomial 108, [100, 45, 21, 47, 43], ⟨579, true, (95963/1000000)⟩⟩, ⟨.polynomial 8, [23, 96, 100, 98, 82], ⟨146, true, (72041/500000)⟩⟩, ⟨.polynomial 81, [58, 94, 22, 99, 81], ⟨137, true, (264341/1000000)⟩⟩, ⟨.polynomial 9, [31, 98, 102, 20, 84], ⟨156, true, (90839/500000)⟩⟩, ⟨.polynomial 99, [103, 53, 22, 36, 44], ⟨169, true, (9629/100000)⟩⟩, ⟨.polynomial 100, [53, 100, 104, 21, 47], ⟨236, true, (137747/500000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (137747/500000)⟩, ⟨169, true, (9629/100000)⟩, ⟨156, true, (90839/500000)⟩, ⟨137, true, (264341/1000000)⟩, ⟨146, true, (72041/500000)⟩, ⟨579, true, (95963/1000000)⟩, ⟨578, true, (116991/1000000)⟩, ⟨457, true, (5867/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [37, 106, 110, 60, 64], ⟨357, true, (63963/500000)⟩⟩, ⟨.polynomial 12, [99, 30, 45, 31, 11, 111, 94], ⟨178, true, (37839/250000)⟩⟩, ⟨.polynomial 13, [36, 110, 99, 52, 29, 111, 83], ⟨56, true, (94459/500000)⟩⟩, ⟨.polynomial 109, [42, 71, 1, 68, 66, 109, 86], ⟨78, true, (110831/500000)⟩⟩, ⟨.polynomial 83, [36, 109, 24, 116, 1, 32, 87], ⟨46, true, (52009/250000)⟩⟩, ⟨.polynomial 17, [2, 30, 23, 117, 34, 110, 88], ⟨68, true, (190151/1000000)⟩⟩, ⟨.polynomial 61, [110, 111, 27, 6, 109, 60, 86], ⟨246, true, (353217/1000000)⟩⟩, ⟨.polynomial 19, [41, 109, 26, 22, 32, 111, 65], ⟨258, true, (285429/1000000)⟩⟩]
def state49 : List Endpoint := [⟨258, true, (285429/1000000)⟩, ⟨246, true, (353217/1000000)⟩, ⟨68, true, (190151/1000000)⟩, ⟨46, true, (52009/250000)⟩, ⟨78, true, (110831/500000)⟩, ⟨56, true, (94459/500000)⟩, ⟨178, true, (37839/250000)⟩, ⟨357, true, (63963/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 20, [73, 106, 114, 39, 118, 36, 86], ⟨27, true, (119793/500000)⟩⟩, ⟨.polynomial 22, [42, 107, 39, 54, 68, 16, 89], ⟨47, true, (48469/250000)⟩⟩, ⟨.polynomial 84, [27, 108, 44, 55, 72, 17, 90], ⟨247, true, (203223/1000000)⟩⟩, ⟨.polynomial 110, [113, 116, 22, 112, 118, 15, 58], ⟨234, true, (32577/250000)⟩⟩, ⟨.polynomial 101, [0, 21, 116, 38, 29, 110, 54], ⟨245, true, (54263/250000)⟩⟩, ⟨.polynomial 111, [112, 16, 26, 111, 115, 22, 54], ⟨345, true, (61943/500000)⟩⟩, ⟨.polynomial 25, [79, 15, 48, 122, 126, 65, 104], ⟨269, true, (4639/25000)⟩⟩, ⟨.polynomial 27, [32, 70, 49, 115, 77, 20, 95], ⟨279, true, (21089/125000)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (21089/125000)⟩, ⟨269, true, (4639/25000)⟩, ⟨345, true, (61943/500000)⟩, ⟨245, true, (54263/250000)⟩, ⟨234, true, (32577/250000)⟩, ⟨247, true, (203223/1000000)⟩, ⟨47, true, (48469/250000)⟩, ⟨27, true, (119793/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨279, true, (21089/125000)⟩, ⟨269, true, (4639/25000)⟩, ⟨345, true, (61943/500000)⟩, ⟨245, true, (54263/250000)⟩, ⟨234, true, (32577/250000)⟩, ⟨247, true, (203223/1000000)⟩, ⟨47, true, (48469/250000)⟩, ⟨27, true, (119793/500000)⟩, ⟨258, true, (285429/1000000)⟩, ⟨246, true, (353217/1000000)⟩, ⟨68, true, (190151/1000000)⟩, ⟨46, true, (52009/250000)⟩, ⟨78, true, (110831/500000)⟩, ⟨56, true, (94459/500000)⟩, ⟨178, true, (37839/250000)⟩, ⟨357, true, (63963/500000)⟩, ⟨236, true, (137747/500000)⟩, ⟨169, true, (9629/100000)⟩, ⟨156, true, (90839/500000)⟩, ⟨137, true, (264341/1000000)⟩, ⟨146, true, (72041/500000)⟩, ⟨579, true, (95963/1000000)⟩, ⟨578, true, (116991/1000000)⟩, ⟨457, true, (5867/62500)⟩, ⟨157, true, (9259/50000)⟩, ⟨148, true, (43267/250000)⟩, ⟨248, true, (29869/250000)⟩, ⟨48, true, (140219/1000000)⟩, ⟨358, true, (110503/1000000)⟩, ⟨268, true, (266333/1000000)⟩, ⟨127, true, (214879/500000)⟩, ⟨125, true, (72383/100000)⟩, ⟨678, true, (76613/500000)⟩, ⟨367, true, (108929/500000)⟩, ⟨37, true, (360893/1000000)⟩, ⟨167, true, (26079/250000)⟩, ⟨269, false, (347347/1000000)⟩, ⟨79, false, (444319/1000000)⟩, ⟨347, true, (39681/250000)⟩, ⟨256, false, (565141/1000000)⟩, ⟨467, true, (58191/500000)⟩, ⟨567, true, (14083/125000)⟩, ⟨78, false, (293569/500000)⟩, ⟨25, true, (1309/3125)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 42, 50, 51, 52, 53, 54, 56, 59, 61, 65, 68, 69, 72, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 85, [49, 43, 67], ⟨235, false, (141323/200000)⟩⟩, ⟨.polynomial 63, [46, 14, 40], ⟨25, false, (590137/1000000)⟩⟩, ⟨.polynomial 28, [9, 83, 79], ⟨25, true, (212793/500000)⟩⟩, ⟨.polynomial 28, [1, 84, 80], ⟨27, false, (404137/1000000)⟩⟩, ⟨.polynomial 64, [49, 83, 40], ⟨29, false, (468261/1000000)⟩⟩, ⟨.polynomial 65, [39, 86, 20], ⟨35, true, (581819/1000000)⟩⟩, ⟨.polynomial 30, [19, 86, 24], ⟨15, true, (115899/250000)⟩⟩, ⟨.polynomial 31, [88, 19, 29], ⟨58, true, (431653/1000000)⟩⟩]
def state51 : List Endpoint := [⟨58, true, (431653/1000000)⟩, ⟨15, true, (115899/250000)⟩, ⟨35, true, (581819/1000000)⟩, ⟨29, false, (468261/1000000)⟩, ⟨27, false, (404137/1000000)⟩, ⟨25, true, (212793/500000)⟩, ⟨25, false, (590137/1000000)⟩, ⟨235, false, (141323/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 86, [89, 45, 52], ⟨59, false, (558833/1000000)⟩⟩, ⟨.polynomial 32, [89, 19, 77], ⟨18, true, (376151/1000000)⟩⟩, ⟨.polynomial 102, [90, 89, 27], ⟨19, true, (28229/100000)⟩⟩, ⟨.polynomial 33, [27, 87, 84], ⟨123, true, (230747/500000)⟩⟩, ⟨.polynomial 67, [0, 60, 66], ⟨138, false, (156709/250000)⟩⟩, ⟨.polynomial 68, [22, 89, 33], ⟨124, true, (590299/1000000)⟩⟩, ⟨.polynomial 69, [69, 91, 38], ⟨127, false, (11223/20000)⟩⟩, ⟨.polynomial 35, [92, 15, 36], ⟨259, true, (14307/40000)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (14307/40000)⟩, ⟨127, false, (11223/20000)⟩, ⟨124, true, (590299/1000000)⟩, ⟨138, false, (156709/250000)⟩, ⟨123, true, (230747/500000)⟩, ⟨19, true, (28229/100000)⟩, ⟨18, true, (376151/1000000)⟩, ⟨59, false, (558833/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [92, 45, 84], ⟨128, true, (452333/1000000)⟩⟩, ⟨.polynomial 38, [93, 18, 34], ⟨129, true, (7497/20000)⟩⟩, ⟨.polynomial 87, [33, 37, 42], ⟨135, true, (577447/1000000)⟩⟩, ⟨.polynomial 70, [34, 52, 60], ⟨356, true, (28653/62500)⟩⟩, ⟨.polynomial 71, [35, 92, 41], ⟨359, true, (316889/1000000)⟩⟩, ⟨.polynomial 39, [44, 91, 45], ⟨145, true, (93013/250000)⟩⟩, ⟨.polynomial 112, [45, 62, 63], ⟨456, true, (161459/500000)⟩⟩, ⟨.polynomial 103, [47, 45, 37], ⟨158, true, (453527/1000000)⟩⟩]
def state53 : List Endpoint := [⟨158, true, (453527/1000000)⟩, ⟨456, true, (161459/500000)⟩, ⟨145, true, (93013/250000)⟩, ⟨359, true, (316889/1000000)⟩, ⟨356, true, (28653/62500)⟩, ⟨135, true, (577447/1000000)⟩, ⟨129, true, (7497/20000)⟩, ⟨128, true, (452333/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 88, [65, 46, 56], ⟨568, true, (382881/1000000)⟩⟩, ⟨.polynomial 89, [32, 67], ⟨28, true, (51039/500000)⟩⟩, ⟨.polynomial 72, [14, 11], ⟨237, true, (52087/250000)⟩⟩, ⟨.polynomial 40, [20], ⟨13, true, (115899/250000)⟩⟩, ⟨.polynomial 41, [6], ⟨134, false, (156987/250000)⟩⟩, ⟨.polynomial 90, [31], ⟨135, false, (438057/500000)⟩⟩, ⟨.polynomial 90, [11], ⟨345, false, (422553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [29, 108, 112, 38, 5, 92], ⟨78, false, (292077/500000)⟩⟩]
def state54 : List Endpoint := [⟨78, false, (292077/500000)⟩, ⟨345, false, (422553/1000000)⟩, ⟨135, false, (438057/500000)⟩, ⟨134, false, (156987/250000)⟩, ⟨13, true, (115899/250000)⟩, ⟨237, true, (52087/250000)⟩, ⟨28, true, (51039/500000)⟩, ⟨568, true, (382881/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [30, 109, 113, 39, 25, 63], ⟨157, true, (187127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [31, 110, 114, 40, 22, 15, 102], ⟨179, true, (167247/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [94, 51, 113, 114, 31, 65, 18], ⟨256, true, (112833/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [95, 52, 114, 115, 42, 65, 35], ⟨267, true, (240473/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [96, 53, 115, 116, 117, 3, 57], ⟨567, true, (113833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [96, 110, 113, 53, 23, 112], ⟨146, true, (145437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [97, 111, 114, 54, 43, 76, 108], ⟨467, true, (3681/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [98, 112, 115, 55, 70, 20], ⟨156, true, (45841/250000)⟩⟩]
def state55 : List Endpoint := [⟨156, true, (45841/250000)⟩, ⟨467, true, (3681/31250)⟩, ⟨146, true, (145437/1000000)⟩, ⟨567, true, (113833/1000000)⟩, ⟨267, true, (240473/1000000)⟩, ⟨256, true, (112833/250000)⟩, ⟨179, true, (167247/1000000)⟩, ⟨157, true, (187127/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [99, 113, 116, 56, 24, 19, 109], ⟨569, true, (40461/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [96, 1, 117, 6, 38, 124], ⟨26, true, (24291/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [97, 2, 118, 7, 97], ⟨256, false, (281483/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [98, 3, 119, 8, 51, 26], ⟨268, true, (137429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [99, 4, 120, 9, 48, 46, 119], ⟨346, true, (296251/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [100, 5, 121, 10, 71, 116, 70], ⟨468, true, (70919/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [101, 6, 122, 11, 101], ⟨156, false, (147499/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, false⟩, [102, 7, 123, 12, 101, 23], ⟨168, false, (122373/500000)⟩⟩]
def state56 : List Endpoint := [⟨168, false, (122373/500000)⟩, ⟨156, false, (147499/500000)⟩, ⟨468, true, (70919/500000)⟩, ⟨346, true, (296251/1000000)⟩, ⟨268, true, (137429/500000)⟩, ⟨256, false, (281483/500000)⟩, ⟨26, true, (24291/250000)⟩, ⟨569, true, (40461/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨168, false, (122373/500000)⟩, ⟨156, false, (147499/500000)⟩, ⟨468, true, (70919/500000)⟩, ⟨346, true, (296251/1000000)⟩, ⟨268, true, (137429/500000)⟩, ⟨256, false, (281483/500000)⟩, ⟨26, true, (24291/250000)⟩, ⟨569, true, (40461/250000)⟩, ⟨156, true, (45841/250000)⟩, ⟨467, true, (3681/31250)⟩, ⟨146, true, (145437/1000000)⟩, ⟨567, true, (113833/1000000)⟩, ⟨267, true, (240473/1000000)⟩, ⟨256, true, (112833/250000)⟩, ⟨179, true, (167247/1000000)⟩, ⟨157, true, (187127/1000000)⟩, ⟨78, false, (292077/500000)⟩, ⟨345, false, (422553/1000000)⟩, ⟨135, false, (438057/500000)⟩, ⟨134, false, (156987/250000)⟩, ⟨13, true, (115899/250000)⟩, ⟨237, true, (52087/250000)⟩, ⟨568, true, (382881/1000000)⟩, ⟨456, true, (161459/500000)⟩, ⟨356, true, (28653/62500)⟩, ⟨129, true, (7497/20000)⟩, ⟨128, true, (452333/1000000)⟩, ⟨259, true, (14307/40000)⟩, ⟨138, false, (156709/250000)⟩, ⟨123, true, (230747/500000)⟩, ⟨19, true, (28229/100000)⟩, ⟨18, true, (376151/1000000)⟩, ⟨59, false, (558833/1000000)⟩, ⟨58, true, (431653/1000000)⟩, ⟨15, true, (115899/250000)⟩, ⟨35, true, (581819/1000000)⟩, ⟨29, false, (468261/1000000)⟩, ⟨27, false, (404137/1000000)⟩, ⟨25, true, (212793/500000)⟩, ⟨25, false, (590137/1000000)⟩, ⟨235, false, (141323/200000)⟩, ⟨279, true, (21089/125000)⟩, ⟨269, true, (4639/25000)⟩, ⟨345, true, (61943/500000)⟩, ⟨245, true, (54263/250000)⟩, ⟨234, true, (32577/250000)⟩, ⟨47, true, (48469/250000)⟩, ⟨258, true, (285429/1000000)⟩, ⟨246, true, (353217/1000000)⟩, ⟨46, true, (52009/250000)⟩, ⟨56, true, (94459/500000)⟩, ⟨178, true, (37839/250000)⟩, ⟨357, true, (63963/500000)⟩, ⟨137, true, (264341/1000000)⟩, ⟨148, true, (43267/250000)⟩, ⟨248, true, (29869/250000)⟩, ⟨48, true, (140219/1000000)⟩, ⟨358, true, (110503/1000000)⟩, ⟨127, true, (214879/500000)⟩, ⟨167, true, (26079/250000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 59, 61, 62, 63, 67, 73, 74, 75, 76, 78, 83, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [71, 15, 58, 93, 71], ⟨127, false, (559203/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [72, 16, 59, 94, 46, 44, 92], ⟨347, true, (32109/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [73, 17, 60, 95, 57, 89, 56], ⟨478, true, (53887/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [8, 14, 15, 96, 39, 35, 98], ⟨79, false, (432839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [9, 15, 16, 97, 33, 22, 93], ⟨137, false, (445553/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [10, 16, 17, 98, 49, 28], ⟨457, true, (97233/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [11, 17, 18, 99, 53, 28], ⟨578, true, (30241/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [12, 18, 19, 100, 34, 14], ⟨579, true, (49529/500000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (49529/500000)⟩, ⟨578, true, (30241/250000)⟩, ⟨457, true, (97233/1000000)⟩, ⟨137, false, (445553/1000000)⟩, ⟨79, false, (432839/1000000)⟩, ⟨478, true, (53887/500000)⟩, ⟨347, true, (32109/200000)⟩, ⟨127, false, (559203/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 1,8, true⟩, [13, 19, 20, 101, 34, 74, 92], ⟨178, false, (206563/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [8, 68, 21, 101, 78, 50], ⟨269, false, (344429/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [9, 69, 22, 102, 35, 24], ⟨169, true, (4887/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [79, 3, 99, 63, 31, 45, 41], ⟨17, true, (164267/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [80, 4, 100, 64, 101, 20, 1], ⟨167, true, (20993/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [80, 28, 99, 7, 111, 48, 33], ⟨37, true, (182087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [81, 29, 100, 8, 70, 47, 45], ⟨78, true, (114937/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [82, 30, 101, 9, 18, 39, 104], ⟨367, true, (222027/1000000)⟩⟩]
def state58 : List Endpoint := [⟨367, true, (222027/1000000)⟩, ⟨78, true, (114937/500000)⟩, ⟨37, true, (182087/500000)⟩, ⟨167, true, (20993/200000)⟩, ⟨17, true, (164267/500000)⟩, ⟨169, true, (4887/50000)⟩, ⟨269, false, (344429/1000000)⟩, ⟨178, false, (206563/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [83, 31, 102, 10, 18, 38, 100], ⟨678, true, (15767/100000)⟩⟩, ⟨.polynomial 48, [3, 114, 69], ⟨35, true, (5851/10000)⟩⟩, ⟨.polynomial 104, [64, 115, 12], ⟨45, true, (384109/1000000)⟩⟩, ⟨.polynomial 91, [68, 115, 29], ⟨14, true, (446473/1000000)⟩⟩, ⟨.polynomial 92, [70, 116, 28], ⟨15, true, (232641/500000)⟩⟩, ⟨.polynomial 49, [118, 6, 14], ⟨58, true, (221919/500000)⟩⟩, ⟨.polynomial 74, [70, 114, 32], ⟨124, true, (295827/500000)⟩⟩, ⟨.polynomial 113, [36, 115, 31], ⟨125, true, (45481/62500)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (45481/62500)⟩, ⟨124, true, (295827/500000)⟩, ⟨58, true, (221919/500000)⟩, ⟨15, true, (232641/500000)⟩, ⟨14, true, (446473/1000000)⟩, ⟨45, true, (384109/1000000)⟩, ⟨35, true, (5851/10000)⟩, ⟨678, true, (15767/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 105, [117, 65, 16], ⟨259, true, (36077/100000)⟩⟩, ⟨.polynomial 93, [117, 37, 12], ⟨127, true, (219219/500000)⟩⟩, ⟨.polynomial 51, [118, 30, 110], ⟨128, true, (230429/500000)⟩⟩, ⟨.polynomial 94, [119, 69, 16], ⟨129, true, (3763/10000)⟩⟩, ⟨.polynomial 95, [80, 81, 43], ⟨135, true, (289697/500000)⟩⟩, ⟨.polynomial 96, [81, 13, 40], ⟨356, true, (231893/500000)⟩⟩, ⟨.polynomial 52, [24, 116, 45], ⟨145, true, (4717/12500)⟩⟩, ⟨.polynomial 75, [25, 40, 42], ⟨456, true, (164429/500000)⟩⟩]
def state60 : List Endpoint := [⟨456, true, (164429/500000)⟩, ⟨145, true, (4717/12500)⟩, ⟨356, true, (231893/500000)⟩, ⟨135, true, (289697/500000)⟩, ⟨129, true, (3763/10000)⟩, ⟨128, true, (230429/500000)⟩, ⟨127, true, (219219/500000)⟩, ⟨259, true, (36077/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨456, true, (164429/500000)⟩, ⟨145, true, (4717/12500)⟩, ⟨356, true, (231893/500000)⟩, ⟨135, true, (289697/500000)⟩, ⟨129, true, (3763/10000)⟩, ⟨128, true, (230429/500000)⟩, ⟨127, true, (219219/500000)⟩, ⟨259, true, (36077/100000)⟩, ⟨125, true, (45481/62500)⟩, ⟨124, true, (295827/500000)⟩, ⟨58, true, (221919/500000)⟩, ⟨15, true, (232641/500000)⟩, ⟨14, true, (446473/1000000)⟩, ⟨45, true, (384109/1000000)⟩, ⟨35, true, (5851/10000)⟩, ⟨678, true, (15767/100000)⟩, ⟨367, true, (222027/1000000)⟩, ⟨37, true, (182087/500000)⟩, ⟨167, true, (20993/200000)⟩, ⟨17, true, (164267/500000)⟩, ⟨269, false, (344429/1000000)⟩, ⟨178, false, (206563/500000)⟩, ⟨578, true, (30241/250000)⟩, ⟨137, false, (445553/1000000)⟩, ⟨79, false, (432839/1000000)⟩, ⟨478, true, (53887/500000)⟩, ⟨347, true, (32109/200000)⟩, ⟨127, false, (559203/1000000)⟩, ⟨168, false, (122373/500000)⟩, ⟨156, false, (147499/500000)⟩, ⟨256, false, (281483/500000)⟩, ⟨26, true, (24291/250000)⟩, ⟨569, true, (40461/250000)⟩, ⟨467, true, (3681/31250)⟩, ⟨567, true, (113833/1000000)⟩, ⟨256, true, (112833/250000)⟩, ⟨179, true, (167247/1000000)⟩, ⟨157, true, (187127/1000000)⟩, ⟨78, false, (292077/500000)⟩, ⟨345, false, (422553/1000000)⟩, ⟨135, false, (438057/500000)⟩, ⟨134, false, (156987/250000)⟩, ⟨13, true, (115899/250000)⟩, ⟨237, true, (52087/250000)⟩, ⟨138, false, (156709/250000)⟩, ⟨123, true, (230747/500000)⟩, ⟨18, true, (376151/1000000)⟩, ⟨27, false, (404137/1000000)⟩, ⟨25, true, (212793/500000)⟩, ⟨25, false, (590137/1000000)⟩, ⟨235, false, (141323/200000)⟩, ⟨345, true, (61943/500000)⟩, ⟨245, true, (54263/250000)⟩, ⟨258, true, (285429/1000000)⟩, ⟨178, true, (37839/250000)⟩, ⟨148, true, (43267/250000)⟩, ⟨358, true, (110503/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 60, 61, 63, 69, 70, 71, 72, 75, 76, 79, 83, 86, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 53, [37, 22, 54], ⟨158, true, (459447/1000000)⟩⟩, ⟨.polynomial 54, [35, 23, 16], ⟨568, true, (392467/1000000)⟩⟩, ⟨.polynomial 76, [47, 55, 93, 10, 69], ⟨235, true, (237569/1000000)⟩⟩, ⟨.polynomial 77, [38, 8, 56, 92, 71], ⟨268, true, (279443/1000000)⟩⟩, ⟨.polynomial 3, [49, 91, 95, 92, 48], ⟨234, true, (134019/1000000)⟩⟩, ⟨.polynomial 97, [50, 61, 96, 8, 55], ⟨138, true, (74213/500000)⟩⟩, ⟨.polynomial 78, [57, 0, 93, 9, 47], ⟨358, true, (115091/1000000)⟩⟩, ⟨.polynomial 4, [102, 91, 20, 94, 46], ⟨48, true, (367/2500)⟩⟩]
def state61 : List Endpoint := [⟨48, true, (367/2500)⟩, ⟨358, true, (115091/1000000)⟩, ⟨138, true, (74213/500000)⟩, ⟨234, true, (134019/1000000)⟩, ⟨268, true, (279443/1000000)⟩, ⟨235, true, (237569/1000000)⟩, ⟨568, true, (392467/1000000)⟩, ⟨158, true, (459447/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 79, [3, 63, 17, 95, 49], ⟨248, true, (124561/1000000)⟩⟩, ⟨.polynomial 5, [97, 93, 96, 10, 48], ⟨148, true, (90147/500000)⟩⟩, ⟨.polynomial 6, [21, 100, 104, 18, 59], ⟨157, true, (94001/500000)⟩⟩, ⟨.polynomial 107, [63, 45, 101, 11, 41], ⟨457, true, (49107/500000)⟩⟩, ⟨.polynomial 80, [102, 10, 65, 46, 42], ⟨578, true, (30637/250000)⟩⟩, ⟨.polynomial 108, [103, 45, 20, 47, 43], ⟨579, true, (24921/250000)⟩⟩, ⟨.polynomial 8, [23, 100, 103, 102, 86], ⟨146, true, (36407/250000)⟩⟩, ⟨.polynomial 81, [60, 98, 21, 103, 85], ⟨137, true, (269973/1000000)⟩⟩]
def state62 : List Endpoint := [⟨137, true, (269973/1000000)⟩, ⟨146, true, (36407/250000)⟩, ⟨579, true, (24921/250000)⟩, ⟨578, true, (30637/250000)⟩, ⟨457, true, (49107/500000)⟩, ⟨157, true, (94001/500000)⟩, ⟨148, true, (90147/500000)⟩, ⟨248, true, (124561/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 9, [24, 102, 105, 19, 88], ⟨156, true, (184183/1000000)⟩⟩, ⟨.polynomial 99, [106, 53, 21, 35, 44], ⟨169, true, (98447/1000000)⟩⟩, ⟨.polynomial 100, [53, 104, 107, 20, 47], ⟨236, true, (18031/62500)⟩⟩, ⟨.polynomial 82, [36, 109, 113, 62, 66], ⟨357, true, (32937/250000)⟩⟩, ⟨.polynomial 12, [103, 30, 45, 31, 10, 114, 98], ⟨178, true, (39199/250000)⟩⟩, ⟨.polynomial 13, [29, 113, 103, 52, 28, 114, 87], ⟨56, true, (11973/62500)⟩⟩, ⟨.polynomial 109, [41, 75, 1, 70, 68, 112, 90], ⟨78, true, (116453/500000)⟩⟩, ⟨.polynomial 83, [36, 112, 23, 119, 1, 32, 91], ⟨46, true, (214037/1000000)⟩⟩]
def state63 : List Endpoint := [⟨46, true, (214037/1000000)⟩, ⟨78, true, (116453/500000)⟩, ⟨56, true, (11973/62500)⟩, ⟨178, true, (39199/250000)⟩, ⟨357, true, (32937/250000)⟩, ⟨236, true, (18031/62500)⟩, ⟨169, true, (98447/1000000)⟩, ⟨156, true, (184183/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 17, [2, 29, 22, 120, 34, 113, 92], ⟨68, true, (3957/20000)⟩⟩, ⟨.polynomial 61, [76, 114, 26, 6, 113, 60, 65], ⟨246, true, (45627/125000)⟩⟩, ⟨.polynomial 19, [34, 113, 25, 21, 31, 77, 67], ⟨258, true, (296751/1000000)⟩⟩, ⟨.polynomial 20, [75, 110, 117, 39, 121, 36, 91], ⟨27, true, (243873/1000000)⟩⟩, ⟨.polynomial 22, [42, 111, 39, 54, 70, 16, 68], ⟨47, true, (9967/50000)⟩⟩, ⟨.polynomial 84, [26, 112, 37, 55, 74, 17, 69], ⟨247, true, (2103/10000)⟩⟩, ⟨.polynomial 110, [117, 119, 21, 116, 121, 15, 58], ⟨234, true, (69003/500000)⟩⟩, ⟨.polynomial 101, [0, 20, 82, 37, 28, 114, 54], ⟨245, true, (229727/1000000)⟩⟩]
def state64 : List Endpoint := [⟨245, true, (229727/1000000)⟩, ⟨234, true, (69003/500000)⟩, ⟨247, true, (2103/10000)⟩, ⟨47, true, (9967/50000)⟩, ⟨27, true, (243873/1000000)⟩, ⟨258, true, (296751/1000000)⟩, ⟨246, true, (45627/125000)⟩, ⟨68, true, (3957/20000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨245, true, (229727/1000000)⟩, ⟨234, true, (69003/500000)⟩, ⟨247, true, (2103/10000)⟩, ⟨47, true, (9967/50000)⟩, ⟨27, true, (243873/1000000)⟩, ⟨258, true, (296751/1000000)⟩, ⟨246, true, (45627/125000)⟩, ⟨68, true, (3957/20000)⟩, ⟨46, true, (214037/1000000)⟩, ⟨78, true, (116453/500000)⟩, ⟨56, true, (11973/62500)⟩, ⟨178, true, (39199/250000)⟩, ⟨357, true, (32937/250000)⟩, ⟨236, true, (18031/62500)⟩, ⟨169, true, (98447/1000000)⟩, ⟨156, true, (184183/1000000)⟩, ⟨137, true, (269973/1000000)⟩, ⟨146, true, (36407/250000)⟩, ⟨579, true, (24921/250000)⟩, ⟨578, true, (30637/250000)⟩, ⟨457, true, (49107/500000)⟩, ⟨157, true, (94001/500000)⟩, ⟨148, true, (90147/500000)⟩, ⟨248, true, (124561/1000000)⟩, ⟨48, true, (367/2500)⟩, ⟨358, true, (115091/1000000)⟩, ⟨268, true, (279443/1000000)⟩, ⟨235, true, (237569/1000000)⟩, ⟨127, true, (219219/500000)⟩, ⟨125, true, (45481/62500)⟩, ⟨678, true, (15767/100000)⟩, ⟨367, true, (222027/1000000)⟩, ⟨37, true, (182087/500000)⟩, ⟨167, true, (20993/200000)⟩, ⟨269, false, (344429/1000000)⟩, ⟨178, false, (206563/500000)⟩, ⟨79, false, (432839/1000000)⟩, ⟨347, true, (32109/200000)⟩, ⟨256, false, (281483/500000)⟩, ⟨569, true, (40461/250000)⟩, ⟨467, true, (3681/31250)⟩, ⟨567, true, (113833/1000000)⟩, ⟨256, true, (112833/250000)⟩, ⟨179, true, (167247/1000000)⟩, ⟨78, false, (292077/500000)⟩, ⟨135, false, (438057/500000)⟩, ⟨123, true, (230747/500000)⟩, ⟨25, true, (212793/500000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 38, 40, 47, 48, 49, 50, 52, 53, 56, 58, 62, 64, 65, 66, 67, 68, 70, 72, 77, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 111, [75, 16, 25, 74, 78, 21, 35], ⟨345, true, (32251/250000)⟩⟩, ⟨.polynomial 25, [48, 15, 30, 84, 88, 40, 67], ⟨269, true, (47207/250000)⟩⟩, ⟨.polynomial 27, [29, 45, 31, 78, 48, 20, 47], ⟨279, true, (35021/200000)⟩⟩, ⟨.polynomial 85, [56, 50, 74], ⟨235, false, (699909/1000000)⟩⟩, ⟨.polynomial 63, [53, 14, 42], ⟨25, false, (18291/31250)⟩⟩, ⟨.polynomial 28, [9, 90, 86], ⟨25, true, (429873/1000000)⟩⟩, ⟨.polynomial 28, [1, 91, 87], ⟨27, false, (24957/62500)⟩⟩, ⟨.polynomial 64, [56, 90, 41], ⟨29, false, (465343/1000000)⟩⟩]
def state65 : List Endpoint := [⟨29, false, (465343/1000000)⟩, ⟨27, false, (24957/62500)⟩, ⟨25, true, (429873/1000000)⟩, ⟨25, false, (18291/31250)⟩, ⟨235, false, (699909/1000000)⟩, ⟨279, true, (35021/200000)⟩, ⟨269, true, (47207/250000)⟩, ⟨345, true, (32251/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [40, 93, 20], ⟨35, true, (294461/500000)⟩⟩, ⟨.polynomial 30, [19, 93, 24], ⟨15, true, (468751/1000000)⟩⟩, ⟨.polynomial 31, [95, 19, 29], ⟨58, true, (224227/500000)⟩⟩, ⟨.polynomial 86, [96, 47, 59], ⟨59, false, (547353/1000000)⟩⟩, ⟨.polynomial 32, [96, 19, 84], ⟨18, true, (7677/20000)⟩⟩, ⟨.polynomial 102, [97, 96, 27], ⟨19, true, (284447/1000000)⟩⟩, ⟨.polynomial 33, [27, 94, 91], ⟨123, true, (7414/15625)⟩⟩, ⟨.polynomial 67, [0, 67, 73], ⟨138, false, (306917/500000)⟩⟩]
def state66 : List Endpoint := [⟨138, false, (306917/500000)⟩, ⟨123, true, (7414/15625)⟩, ⟨19, true, (284447/1000000)⟩, ⟨18, true, (7677/20000)⟩, ⟨59, false, (547353/1000000)⟩, ⟨58, true, (224227/500000)⟩, ⟨15, true, (468751/1000000)⟩, ⟨35, true, (294461/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [22, 96, 33], ⟨124, true, (150911/250000)⟩⟩, ⟨.polynomial 34, [59, 97, 32], ⟨125, true, (145703/200000)⟩⟩, ⟨.polynomial 35, [99, 15, 36], ⟨259, true, (367789/1000000)⟩⟩, ⟨.polynomial 37, [99, 45, 91], ⟨128, true, (465443/1000000)⟩⟩, ⟨.polynomial 38, [100, 18, 34], ⟨129, true, (15211/40000)⟩⟩, ⟨.polynomial 87, [33, 37, 42], ⟨135, true, (589723/1000000)⟩⟩, ⟨.polynomial 70, [34, 53, 63], ⟨356, true, (58451/125000)⟩⟩, ⟨.polynomial 71, [35, 99, 41], ⟨359, true, (20277/62500)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (20277/62500)⟩, ⟨356, true, (58451/125000)⟩, ⟨135, true, (589723/1000000)⟩, ⟨129, true, (15211/40000)⟩, ⟨128, true, (465443/1000000)⟩, ⟨259, true, (367789/1000000)⟩, ⟨125, true, (145703/200000)⟩, ⟨124, true, (150911/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 39, [44, 98, 45], ⟨145, true, (23701/62500)⟩⟩, ⟨.polynomial 112, [45, 65, 66], ⟨456, true, (329839/1000000)⟩⟩, ⟨.polynomial 103, [47, 45, 37], ⟨158, true, (233673/500000)⟩⟩, ⟨.polynomial 88, [68, 46, 57], ⟨568, true, (394051/1000000)⟩⟩, ⟨.polynomial 89, [32, 72], ⟨28, true, (13077/125000)⟩⟩, ⟨.polynomial 40, [19], ⟨13, true, (468751/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (38799/62500)⟩⟩, ⟨.polynomial 90, [30], ⟨135, false, (217749/250000)⟩⟩]
def state68 : List Endpoint := [⟨135, false, (217749/250000)⟩, ⟨134, false, (38799/62500)⟩, ⟨13, true, (468751/1000000)⟩, ⟨28, true, (13077/125000)⟩, ⟨568, true, (394051/1000000)⟩, ⟨158, true, (233673/500000)⟩, ⟨456, true, (329839/1000000)⟩, ⟨145, true, (23701/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 90, [10], ⟨345, false, (410277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [28, 114, 118, 37, 4, 98], ⟨78, false, (581341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [29, 115, 119, 38, 24, 16], ⟨157, true, (190233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [30, 116, 120, 39, 21, 14, 108], ⟨179, true, (169063/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [100, 50, 119, 120, 30, 18, 17], ⟨256, true, (91859/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [101, 51, 120, 121, 41, 65, 34], ⟨267, true, (247231/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [102, 52, 121, 122, 123, 3, 56], ⟨567, true, (57649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [102, 116, 119, 52, 22, 118], ⟨146, true, (147317/1000000)⟩⟩]
def state69 : List Endpoint := [⟨146, true, (147317/1000000)⟩, ⟨567, true, (57649/500000)⟩, ⟨267, true, (247231/1000000)⟩, ⟨256, true, (91859/200000)⟩, ⟨179, true, (169063/1000000)⟩, ⟨157, true, (190233/1000000)⟩, ⟨78, false, (581341/1000000)⟩, ⟨345, false, (410277/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨146, true, (147317/1000000)⟩, ⟨567, true, (57649/500000)⟩, ⟨267, true, (247231/1000000)⟩, ⟨256, true, (91859/200000)⟩, ⟨179, true, (169063/1000000)⟩, ⟨157, true, (190233/1000000)⟩, ⟨78, false, (581341/1000000)⟩, ⟨345, false, (410277/1000000)⟩, ⟨135, false, (217749/250000)⟩, ⟨134, false, (38799/62500)⟩, ⟨13, true, (468751/1000000)⟩, ⟨568, true, (394051/1000000)⟩, ⟨158, true, (233673/500000)⟩, ⟨456, true, (329839/1000000)⟩, ⟨359, true, (20277/62500)⟩, ⟨356, true, (58451/125000)⟩, ⟨135, true, (589723/1000000)⟩, ⟨129, true, (15211/40000)⟩, ⟨128, true, (465443/1000000)⟩, ⟨259, true, (367789/1000000)⟩, ⟨125, true, (145703/200000)⟩, ⟨138, false, (306917/500000)⟩, ⟨123, true, (7414/15625)⟩, ⟨19, true, (284447/1000000)⟩, ⟨18, true, (7677/20000)⟩, ⟨59, false, (547353/1000000)⟩, ⟨58, true, (224227/500000)⟩, ⟨15, true, (468751/1000000)⟩, ⟨35, true, (294461/500000)⟩, ⟨29, false, (465343/1000000)⟩, ⟨27, false, (24957/62500)⟩, ⟨25, true, (429873/1000000)⟩, ⟨25, false, (18291/31250)⟩, ⟨235, false, (699909/1000000)⟩, ⟨279, true, (35021/200000)⟩, ⟨269, true, (47207/250000)⟩, ⟨345, true, (32251/250000)⟩, ⟨245, true, (229727/1000000)⟩, ⟨234, true, (69003/500000)⟩, ⟨247, true, (2103/10000)⟩, ⟨47, true, (9967/50000)⟩, ⟨258, true, (296751/1000000)⟩, ⟨246, true, (45627/125000)⟩, ⟨46, true, (214037/1000000)⟩, ⟨56, true, (11973/62500)⟩, ⟨178, true, (39199/250000)⟩, ⟨357, true, (32937/250000)⟩, ⟨236, true, (18031/62500)⟩, ⟨137, true, (269973/1000000)⟩, ⟨148, true, (90147/500000)⟩, ⟨248, true, (124561/1000000)⟩, ⟨48, true, (367/2500)⟩, ⟨358, true, (115091/1000000)⟩, ⟨235, true, (237569/1000000)⟩, ⟨127, true, (219219/500000)⟩, ⟨167, true, (20993/200000)⟩, ⟨347, true, (32109/200000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 50, 51, 52, 53, 56, 62, 63, 64, 65, 67, 68, 73, 77, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [71, 85, 88, 47, 39, 56, 82], ⟨467, true, (59523/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [72, 86, 89, 48, 21, 17], ⟨156, true, (92877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 87, 90, 49, 21, 16, 83], ⟨569, true, (41083/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [70, 1, 91, 6, 34, 98], ⟨26, true, (49261/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [71, 2, 92, 7, 71], ⟨256, false, (8759/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [72, 3, 93, 8, 46, 23], ⟨268, true, (143789/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [73, 4, 94, 9, 44, 42, 93], ⟨346, true, (151087/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [74, 5, 95, 10, 57, 90, 56], ⟨468, true, (147753/1000000)⟩⟩]
def state70 : List Endpoint := [⟨468, true, (147753/1000000)⟩, ⟨346, true, (151087/500000)⟩, ⟨268, true, (143789/500000)⟩, ⟨256, false, (8759/15625)⟩, ⟨26, true, (49261/500000)⟩, ⟨569, true, (41083/250000)⟩, ⟨156, true, (92877/500000)⟩, ⟨467, true, (59523/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [75, 6, 96, 11, 75], ⟨156, false, (57407/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, false⟩, [76, 7, 97, 12, 75, 21], ⟨168, false, (58813/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [77, 15, 64, 99, 77], ⟨127, false, (556097/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [78, 16, 65, 100, 49, 47, 98], ⟨347, true, (33141/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [79, 17, 66, 101, 62, 95, 61], ⟨478, true, (4393/40000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [8, 14, 15, 102, 42, 38, 104], ⟨79, false, (424251/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [9, 15, 16, 103, 36, 22, 99], ⟨137, false, (434331/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [10, 16, 17, 104, 52, 28], ⟨457, true, (10197/100000)⟩⟩]
def state71 : List Endpoint := [⟨457, true, (10197/100000)⟩, ⟨137, false, (434331/1000000)⟩, ⟨79, false, (424251/1000000)⟩, ⟨478, true, (4393/40000)⟩, ⟨347, true, (33141/200000)⟩, ⟨127, false, (556097/1000000)⟩, ⟨168, false, (58813/250000)⟩, ⟨156, false, (57407/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [11, 17, 18, 105, 57, 27], ⟨578, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [12, 18, 19, 106, 36, 14], ⟨579, true, (25727/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,8, true⟩, [13, 19, 20, 107, 36, 80, 98], ⟨178, false, (405357/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [8, 74, 21, 107, 84, 53], ⟨269, false, (341397/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [9, 75, 22, 108, 37, 24], ⟨169, true, (100051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [85, 3, 105, 67, 31, 48, 44], ⟨17, true, (166199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [86, 4, 106, 68, 107, 20, 1], ⟨167, true, (105689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [86, 28, 105, 7, 117, 51, 33], ⟨37, true, (45979/125000)⟩⟩]
def state72 : List Endpoint := [⟨37, true, (45979/125000)⟩, ⟨167, true, (105689/1000000)⟩, ⟨17, true, (166199/500000)⟩, ⟨169, true, (100051/1000000)⟩, ⟨269, false, (341397/1000000)⟩, ⟨178, false, (405357/1000000)⟩, ⟨579, true, (25727/250000)⟩, ⟨578, true, (15801/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [87, 29, 106, 8, 75, 50, 48], ⟨78, true, (60091/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [88, 30, 107, 9, 63, 78, 47], ⟨237, true, (43213/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [89, 31, 108, 10, 19, 41, 111], ⟨367, true, (226703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [90, 32, 109, 11, 19, 38, 107], ⟨678, true, (161819/1000000)⟩⟩, ⟨.polynomial 48, [4, 121, 74], ⟨35, true, (29629/50000)⟩⟩, ⟨.polynomial 104, [69, 122, 13], ⟨45, true, (39431/100000)⟩⟩, ⟨.polynomial 91, [73, 122, 30], ⟨14, true, (227177/500000)⟩⟩, ⟨.polynomial 92, [75, 123, 29], ⟨15, true, (235161/500000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (235161/500000)⟩, ⟨14, true, (227177/500000)⟩, ⟨45, true, (39431/100000)⟩, ⟨35, true, (29629/50000)⟩, ⟨678, true, (161819/1000000)⟩, ⟨367, true, (226703/1000000)⟩, ⟨237, true, (43213/200000)⟩, ⟨78, true, (60091/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 49, [125, 7, 15], ⟨58, true, (114943/250000)⟩⟩, ⟨.polynomial 0, [125, 124, 12], ⟨19, true, (286051/1000000)⟩⟩, ⟨.polynomial 74, [76, 122, 34], ⟨124, true, (605333/1000000)⟩⟩, ⟨.polynomial 113, [38, 123, 33], ⟨125, true, (738049/1000000)⟩⟩, ⟨.polynomial 105, [125, 70, 18], ⟨259, true, (371013/1000000)⟩⟩, ⟨.polynomial 93, [125, 39, 14], ⟨127, true, (2787/6250)⟩⟩, ⟨.polynomial 51, [126, 32, 118], ⟨128, true, (236789/500000)⟩⟩, ⟨.polynomial 94, [127, 74, 18], ⟨129, true, (381879/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (381879/1000000)⟩, ⟨128, true, (236789/500000)⟩, ⟨127, true, (2787/6250)⟩, ⟨259, true, (371013/1000000)⟩, ⟨125, true, (738049/1000000)⟩, ⟨124, true, (605333/1000000)⟩, ⟨19, true, (286051/1000000)⟩, ⟨58, true, (114943/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨129, true, (381879/1000000)⟩, ⟨128, true, (236789/500000)⟩, ⟨127, true, (2787/6250)⟩, ⟨259, true, (371013/1000000)⟩, ⟨125, true, (738049/1000000)⟩, ⟨124, true, (605333/1000000)⟩, ⟨19, true, (286051/1000000)⟩, ⟨58, true, (114943/250000)⟩, ⟨15, true, (235161/500000)⟩, ⟨14, true, (227177/500000)⟩, ⟨45, true, (39431/100000)⟩, ⟨35, true, (29629/50000)⟩, ⟨678, true, (161819/1000000)⟩, ⟨367, true, (226703/1000000)⟩, ⟨237, true, (43213/200000)⟩, ⟨37, true, (45979/125000)⟩, ⟨167, true, (105689/1000000)⟩, ⟨17, true, (166199/500000)⟩, ⟨269, false, (341397/1000000)⟩, ⟨178, false, (405357/1000000)⟩, ⟨578, true, (15801/125000)⟩, ⟨457, true, (10197/100000)⟩, ⟨137, false, (434331/1000000)⟩, ⟨79, false, (424251/1000000)⟩, ⟨478, true, (4393/40000)⟩, ⟨347, true, (33141/200000)⟩, ⟨127, false, (556097/1000000)⟩, ⟨168, false, (58813/250000)⟩, ⟨156, false, (57407/200000)⟩, ⟨256, false, (8759/15625)⟩, ⟨26, true, (49261/500000)⟩, ⟨569, true, (41083/250000)⟩, ⟨467, true, (59523/500000)⟩, ⟨567, true, (57649/500000)⟩, ⟨256, true, (91859/200000)⟩, ⟨179, true, (169063/1000000)⟩, ⟨157, true, (190233/1000000)⟩, ⟨78, false, (581341/1000000)⟩, ⟨345, false, (410277/1000000)⟩, ⟨135, false, (217749/250000)⟩, ⟨134, false, (38799/62500)⟩, ⟨138, false, (306917/500000)⟩, ⟨123, true, (7414/15625)⟩, ⟨18, true, (7677/20000)⟩, ⟨27, false, (24957/62500)⟩, ⟨25, true, (429873/1000000)⟩, ⟨25, false, (18291/31250)⟩, ⟨235, false, (699909/1000000)⟩, ⟨345, true, (32251/250000)⟩, ⟨245, true, (229727/1000000)⟩, ⟨258, true, (296751/1000000)⟩, ⟨178, true, (39199/250000)⟩, ⟨357, true, (32937/250000)⟩, ⟨137, true, (269973/1000000)⟩, ⟨148, true, (90147/500000)⟩, ⟨358, true, (115091/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 39, 41, 43, 44, 45, 46, 47, 48, 49, 61, 62, 64, 70, 71, 72, 73, 76, 77, 81, 85, 86, 88, 89, 92, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 95, [52, 53, 36], ⟨135, true, (295977/500000)⟩⟩, ⟨.polynomial 96, [53, 14, 34], ⟨356, true, (473749/1000000)⟩⟩, ⟨.polynomial 52, [23, 83, 38], ⟨145, true, (385203/1000000)⟩⟩, ⟨.polynomial 75, [24, 35, 36], ⟨456, true, (168157/500000)⟩⟩, ⟨.polynomial 53, [40, 24, 55], ⟨158, true, (473437/1000000)⟩⟩, ⟨.polynomial 54, [38, 25, 17], ⟨568, true, (16141/40000)⟩⟩, ⟨.polynomial 76, [48, 56, 95, 10, 71], ⟨235, true, (249539/1000000)⟩⟩, ⟨.polynomial 77, [41, 8, 57, 94, 73], ⟨268, true, (29203/100000)⟩⟩]
def state75 : List Endpoint := [⟨268, true, (29203/100000)⟩, ⟨235, true, (249539/1000000)⟩, ⟨568, true, (16141/40000)⟩, ⟨158, true, (473437/1000000)⟩, ⟨456, true, (168157/500000)⟩, ⟨145, true, (385203/1000000)⟩, ⟨356, true, (473749/1000000)⟩, ⟨135, true, (295977/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 3, [50, 93, 97, 94, 49], ⟨234, true, (34707/250000)⟩⟩, ⟨.polynomial 97, [51, 64, 98, 8, 56], ⟨138, true, (3917/25000)⟩⟩, ⟨.polynomial 78, [58, 0, 95, 9, 50], ⟨358, true, (3031/25000)⟩⟩, ⟨.polynomial 4, [104, 93, 21, 96, 49], ⟨48, true, (30701/200000)⟩⟩, ⟨.polynomial 79, [3, 66, 17, 97, 52], ⟨248, true, (26201/200000)⟩⟩, ⟨.polynomial 5, [99, 95, 98, 10, 51], ⟨148, true, (93733/500000)⟩⟩, ⟨.polynomial 6, [22, 102, 106, 18, 60], ⟨157, true, (191997/1000000)⟩⟩, ⟨.polynomial 107, [64, 48, 103, 11, 44], ⟨457, true, (25761/250000)⟩⟩]
def state76 : List Endpoint := [⟨457, true, (25761/250000)⟩, ⟨157, true, (191997/1000000)⟩, ⟨148, true, (93733/500000)⟩, ⟨248, true, (26201/200000)⟩, ⟨48, true, (30701/200000)⟩, ⟨358, true, (3031/25000)⟩, ⟨138, true, (3917/25000)⟩, ⟨234, true, (34707/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 80, [104, 10, 66, 49, 45], ⟨578, true, (6399/50000)⟩⟩, ⟨.polynomial 108, [105, 48, 20, 50, 46], ⟨579, true, (103571/1000000)⟩⟩, ⟨.polynomial 8, [23, 102, 105, 104, 88], ⟨146, true, (29511/200000)⟩⟩, ⟨.polynomial 81, [61, 100, 21, 105, 87], ⟨137, true, (68781/250000)⟩⟩, ⟨.polynomial 9, [24, 104, 107, 19, 90], ⟨156, true, (46853/250000)⟩⟩, ⟨.polynomial 99, [108, 56, 21, 37, 47], ⟨169, true, (100851/1000000)⟩⟩, ⟨.polynomial 100, [56, 106, 109, 20, 50], ⟨236, true, (75577/250000)⟩⟩, ⟨.polynomial 82, [38, 111, 115, 37, 67], ⟨357, true, (135989/1000000)⟩⟩]
def state77 : List Endpoint := [⟨357, true, (135989/1000000)⟩, ⟨236, true, (75577/250000)⟩, ⟨169, true, (100851/1000000)⟩, ⟨156, true, (46853/250000)⟩, ⟨137, true, (68781/250000)⟩, ⟨146, true, (29511/200000)⟩, ⟨579, true, (103571/1000000)⟩, ⟨578, true, (6399/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 114, [110, 116, 105, 35, 49, 32, 46], ⟨45, true, (100231/250000)⟩⟩, ⟨.polynomial 12, [106, 32, 49, 33, 11, 117, 101], ⟨178, true, (10131/62500)⟩⟩, ⟨.polynomial 13, [30, 116, 106, 56, 29, 117, 90], ⟨56, true, (48779/250000)⟩⟩, ⟨.polynomial 109, [44, 77, 1, 72, 70, 115, 93], ⟨78, true, (3798/15625)⟩⟩, ⟨.polynomial 83, [3, 115, 24, 122, 1, 33, 94], ⟨46, true, (222407/1000000)⟩⟩, ⟨.polynomial 17, [2, 30, 23, 123, 36, 116, 95], ⟨68, true, (102873/500000)⟩⟩, ⟨.polynomial 61, [78, 117, 27, 7, 116, 64, 69], ⟨246, true, (380453/1000000)⟩⟩, ⟨.polynomial 19, [35, 116, 26, 22, 32, 79, 71], ⟨258, true, (314857/1000000)⟩⟩]
def state78 : List Endpoint := [⟨258, true, (314857/1000000)⟩, ⟨246, true, (380453/1000000)⟩, ⟨68, true, (102873/500000)⟩, ⟨46, true, (222407/1000000)⟩, ⟨78, true, (3798/15625)⟩, ⟨56, true, (48779/250000)⟩, ⟨178, true, (10131/62500)⟩, ⟨45, true, (100231/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨258, true, (314857/1000000)⟩, ⟨246, true, (380453/1000000)⟩, ⟨68, true, (102873/500000)⟩, ⟨46, true, (222407/1000000)⟩, ⟨78, true, (3798/15625)⟩, ⟨56, true, (48779/250000)⟩, ⟨178, true, (10131/62500)⟩, ⟨357, true, (135989/1000000)⟩, ⟨236, true, (75577/250000)⟩, ⟨169, true, (100851/1000000)⟩, ⟨156, true, (46853/250000)⟩, ⟨137, true, (68781/250000)⟩, ⟨146, true, (29511/200000)⟩, ⟨579, true, (103571/1000000)⟩, ⟨578, true, (6399/50000)⟩, ⟨457, true, (25761/250000)⟩, ⟨157, true, (191997/1000000)⟩, ⟨148, true, (93733/500000)⟩, ⟨248, true, (26201/200000)⟩, ⟨48, true, (30701/200000)⟩, ⟨358, true, (3031/25000)⟩, ⟨268, true, (29203/100000)⟩, ⟨235, true, (249539/1000000)⟩, ⟨127, true, (2787/6250)⟩, ⟨125, true, (738049/1000000)⟩, ⟨124, true, (605333/1000000)⟩, ⟨19, true, (286051/1000000)⟩, ⟨15, true, (235161/500000)⟩, ⟨14, true, (227177/500000)⟩, ⟨678, true, (161819/1000000)⟩, ⟨367, true, (226703/1000000)⟩, ⟨37, true, (45979/125000)⟩, ⟨167, true, (105689/1000000)⟩, ⟨269, false, (341397/1000000)⟩, ⟨178, false, (405357/1000000)⟩, ⟨137, false, (434331/1000000)⟩, ⟨79, false, (424251/1000000)⟩, ⟨347, true, (33141/200000)⟩, ⟨168, false, (58813/250000)⟩, ⟨256, false, (8759/15625)⟩, ⟨569, true, (41083/250000)⟩, ⟨467, true, (59523/500000)⟩, ⟨567, true, (57649/500000)⟩, ⟨256, true, (91859/200000)⟩, ⟨179, true, (169063/1000000)⟩, ⟨78, false, (581341/1000000)⟩, ⟨135, false, (217749/250000)⟩, ⟨123, true, (7414/15625)⟩, ⟨25, true, (429873/1000000)⟩, ⟨345, true, (32251/250000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 34, 36, 37, 38, 40, 41, 44, 45, 47, 48, 50, 51, 54, 55, 57, 59, 61, 63, 64, 65, 66, 67, 69, 71, 74, 77, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 115, [27, 77, 74, 31, 26, 7, 35], ⟨59, true, (26903/100000)⟩⟩, ⟨.polynomial 20, [49, 76, 83, 29, 87, 26, 57], ⟨27, true, (12409/50000)⟩⟩, ⟨.polynomial 84, [24, 77, 26, 39, 49, 17, 48], ⟨247, true, (27899/125000)⟩⟩, ⟨.polynomial 110, [82, 84, 21, 81, 86, 15, 41], ⟨234, true, (29377/200000)⟩⟩, ⟨.polynomial 101, [0, 20, 53, 27, 26, 79, 39], ⟨245, true, (31351/125000)⟩⟩, ⟨.polynomial 111, [81, 16, 25, 80, 84, 21, 39], ⟨345, true, (67493/500000)⟩⟩, ⟨.polynomial 25, [54, 15, 30, 90, 94, 46, 73], ⟨269, true, (192843/1000000)⟩⟩, ⟨.polynomial 27, [29, 51, 31, 84, 54, 20, 53], ⟨279, true, (183663/1000000)⟩⟩]
def state79 : List Endpoint := [⟨279, true, (183663/1000000)⟩, ⟨269, true, (192843/1000000)⟩, ⟨345, true, (67493/500000)⟩, ⟨245, true, (31351/125000)⟩, ⟨234, true, (29377/200000)⟩, ⟨247, true, (27899/125000)⟩, ⟨27, true, (12409/50000)⟩, ⟨59, true, (26903/100000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 85, [62, 56, 80], ⟨235, false, (347811/500000)⟩⟩, ⟨.polynomial 116, [57, 61, 69], ⟨15, false, (658457/1000000)⟩⟩, ⟨.polynomial 63, [61, 15, 49], ⟨25, false, (289687/500000)⟩⟩, ⟨.polynomial 28, [9, 97, 93], ⟨25, true, (21709/50000)⟩⟩, ⟨.polynomial 28, [1, 98, 94], ⟨27, false, (196687/500000)⟩⟩, ⟨.polynomial 64, [64, 97, 46], ⟨29, false, (462311/1000000)⟩⟩, ⟨.polynomial 65, [45, 100, 21], ⟨35, true, (596821/1000000)⟩⟩, ⟨.polynomial 30, [20, 100, 25], ⟨15, true, (59441/125000)⟩⟩]
def state80 : List Endpoint := [⟨15, true, (59441/125000)⟩, ⟨35, true, (596821/1000000)⟩, ⟨29, false, (462311/1000000)⟩, ⟨27, false, (196687/500000)⟩, ⟨25, true, (21709/50000)⟩, ⟨25, false, (289687/500000)⟩, ⟨15, false, (658457/1000000)⟩, ⟨235, false, (347811/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 31, [102, 20, 30], ⟨58, true, (116013/250000)⟩⟩, ⟨.polynomial 86, [103, 53, 67], ⟨59, false, (107753/200000)⟩⟩, ⟨.polynomial 32, [103, 20, 91], ⟨18, true, (195873/500000)⟩⟩, ⟨.polynomial 102, [104, 103, 28], ⟨19, true, (286851/1000000)⟩⟩, ⟨.polynomial 33, [28, 101, 98], ⟨123, true, (122077/250000)⟩⟩, ⟨.polynomial 68, [22, 102, 33], ⟨124, true, (38813/62500)⟩⟩, ⟨.polynomial 34, [65, 103, 32], ⟨125, true, (739707/1000000)⟩⟩, ⟨.polynomial 35, [105, 15, 36], ⟨259, true, (190117/500000)⟩⟩]
def state81 : List Endpoint := [⟨259, true, (190117/500000)⟩, ⟨125, true, (739707/1000000)⟩, ⟨124, true, (38813/62500)⟩, ⟨123, true, (122077/250000)⟩, ⟨19, true, (286851/1000000)⟩, ⟨18, true, (195873/500000)⟩, ⟨59, false, (107753/200000)⟩, ⟨58, true, (116013/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 37, [105, 45, 97], ⟨128, true, (47803/100000)⟩⟩, ⟨.polynomial 38, [106, 18, 34], ⟨129, true, (193347/500000)⟩⟩, ⟨.polynomial 87, [33, 37, 42], ⟨135, true, (60311/100000)⟩⟩, ⟨.polynomial 70, [34, 57, 69], ⟨356, true, (47799/100000)⟩⟩, ⟨.polynomial 71, [35, 105, 41], ⟨359, true, (4157/12500)⟩⟩, ⟨.polynomial 39, [44, 104, 45], ⟨145, true, (388041/1000000)⟩⟩, ⟨.polynomial 112, [45, 71, 72], ⟨456, true, (84347/250000)⟩⟩, ⟨.polynomial 103, [47, 45, 37], ⟨158, true, (482073/1000000)⟩⟩]
def state82 : List Endpoint := [⟨158, true, (482073/1000000)⟩, ⟨456, true, (84347/250000)⟩, ⟨145, true, (388041/1000000)⟩, ⟨359, true, (4157/12500)⟩, ⟨356, true, (47799/100000)⟩, ⟨135, true, (60311/100000)⟩, ⟨129, true, (193347/500000)⟩, ⟨128, true, (47803/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 88, [74, 46, 61], ⟨568, true, (405097/1000000)⟩⟩, ⟨.polynomial 89, [31, 78], ⟨28, true, (53573/500000)⟩⟩, ⟨.polynomial 40, [18], ⟨13, true, (59441/125000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (611959/1000000)⟩⟩, ⟨.polynomial 90, [30], ⟨135, false, (432507/500000)⟩⟩, ⟨.polynomial 90, [10], ⟨345, false, (39689/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [27, 120, 124, 36, 4, 104], ⟨78, false, (577909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [28, 121, 125, 37, 23, 16], ⟨157, true, (195067/1000000)⟩⟩]
def state83 : List Endpoint := [⟨157, true, (195067/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨345, false, (39689/100000)⟩, ⟨135, false, (432507/500000)⟩, ⟨134, false, (611959/1000000)⟩, ⟨13, true, (59441/125000)⟩, ⟨28, true, (53573/500000)⟩, ⟨568, true, (405097/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨157, true, (195067/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨345, false, (39689/100000)⟩, ⟨135, false, (432507/500000)⟩, ⟨134, false, (611959/1000000)⟩, ⟨13, true, (59441/125000)⟩, ⟨568, true, (405097/1000000)⟩, ⟨158, true, (482073/1000000)⟩, ⟨456, true, (84347/250000)⟩, ⟨359, true, (4157/12500)⟩, ⟨356, true, (47799/100000)⟩, ⟨135, true, (60311/100000)⟩, ⟨129, true, (193347/500000)⟩, ⟨128, true, (47803/100000)⟩, ⟨259, true, (190117/500000)⟩, ⟨125, true, (739707/1000000)⟩, ⟨124, true, (38813/62500)⟩, ⟨123, true, (122077/250000)⟩, ⟨19, true, (286851/1000000)⟩, ⟨18, true, (195873/500000)⟩, ⟨59, false, (107753/200000)⟩, ⟨58, true, (116013/250000)⟩, ⟨35, true, (596821/1000000)⟩, ⟨29, false, (462311/1000000)⟩, ⟨27, false, (196687/500000)⟩, ⟨25, true, (21709/50000)⟩, ⟨25, false, (289687/500000)⟩, ⟨15, false, (658457/1000000)⟩, ⟨235, false, (347811/500000)⟩, ⟨279, true, (183663/1000000)⟩, ⟨269, true, (192843/1000000)⟩, ⟨345, true, (67493/500000)⟩, ⟨245, true, (31351/125000)⟩, ⟨234, true, (29377/200000)⟩, ⟨247, true, (27899/125000)⟩, ⟨27, true, (12409/50000)⟩, ⟨59, true, (26903/100000)⟩, ⟨258, true, (314857/1000000)⟩, ⟨246, true, (380453/1000000)⟩, ⟨46, true, (222407/1000000)⟩, ⟨56, true, (48779/250000)⟩, ⟨178, true, (10131/62500)⟩, ⟨357, true, (135989/1000000)⟩, ⟨236, true, (75577/250000)⟩, ⟨169, true, (100851/1000000)⟩, ⟨137, true, (68781/250000)⟩, ⟨148, true, (93733/500000)⟩, ⟨248, true, (26201/200000)⟩, ⟨48, true, (30701/200000)⟩, ⟨358, true, (3031/25000)⟩, ⟨235, true, (249539/1000000)⟩, ⟨127, true, (2787/6250)⟩, ⟨167, true, (105689/1000000)⟩, ⟨347, true, (33141/200000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 51, 57, 58, 59, 60, 62, 63, 72, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [26, 85, 89, 35, 36, 14], ⟨579, true, (52109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [27, 86, 90, 36, 19, 13, 78], ⟨179, true, (171259/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [71, 46, 89, 90, 27, 17, 16], ⟨256, true, (234961/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [72, 47, 90, 91, 38, 54, 32], ⟨267, true, (5099/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [73, 48, 91, 92, 93, 4, 3], ⟨567, true, (29327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [73, 86, 89, 48, 21, 88], ⟨146, true, (37441/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 87, 90, 49, 40, 59, 84], ⟨467, true, (12159/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [75, 88, 91, 50, 22, 18], ⟨156, true, (94609/500000)⟩⟩]
def state84 : List Endpoint := [⟨156, true, (94609/500000)⟩, ⟨467, true, (12159/100000)⟩, ⟨146, true, (37441/250000)⟩, ⟨567, true, (29327/250000)⟩, ⟨267, true, (5099/20000)⟩, ⟨256, true, (234961/500000)⟩, ⟨179, true, (171259/1000000)⟩, ⟨579, true, (52109/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 89, 92, 51, 22, 17, 85], ⟨569, true, (167231/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [73, 1, 93, 6, 34, 100], ⟨26, true, (6261/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [74, 2, 94, 7, 74], ⟨256, false, (69639/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [75, 3, 95, 8, 48, 24], ⟨268, true, (12101/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [76, 4, 96, 9, 45, 43, 95], ⟨346, true, (154729/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [77, 5, 97, 10, 60, 92, 59], ⟨468, true, (154457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [78, 6, 98, 11, 78], ⟨156, false, (34551/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, false⟩, [79, 7, 99, 12, 78, 22], ⟨168, false, (222993/1000000)⟩⟩]
def state85 : List Endpoint := [⟨168, false, (222993/1000000)⟩, ⟨156, false, (34551/125000)⟩, ⟨468, true, (154457/1000000)⟩, ⟨346, true, (154729/500000)⟩, ⟨268, true, (12101/40000)⟩, ⟨256, false, (69639/125000)⟩, ⟨26, true, (6261/62500)⟩, ⟨569, true, (167231/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [80, 16, 67, 101, 80], ⟨127, false, (551263/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [81, 17, 68, 102, 50, 48, 100], ⟨347, true, (171749/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [82, 18, 69, 103, 65, 97, 64], ⟨478, true, (112299/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [8, 14, 15, 104, 42, 39, 106], ⟨79, false, (83441/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,6, false⟩, [9, 15, 16, 105, 9], ⟨267, false, (86701/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [10, 16, 17, 106, 38, 24, 102], ⟨137, false, (420129/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [11, 17, 18, 107, 54, 30], ⟨457, true, (27283/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [12, 18, 19, 108, 60, 29], ⟨578, true, (133921/1000000)⟩⟩]
def state86 : List Endpoint := [⟨578, true, (133921/1000000)⟩, ⟨457, true, (27283/250000)⟩, ⟨137, false, (420129/1000000)⟩, ⟨267, false, (86701/250000)⟩, ⟨79, false, (83441/200000)⟩, ⟨478, true, (112299/1000000)⟩, ⟨347, true, (171749/1000000)⟩, ⟨127, false, (551263/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [13, 19, 20, 109, 38, 15], ⟨579, true, (5399/50000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,8, true⟩, [14, 20, 21, 110, 38, 84, 101], ⟨178, false, (24717/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [9, 78, 22, 110, 88, 55], ⟨269, false, (42143/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [10, 79, 23, 111, 39, 25], ⟨169, true, (103029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [89, 3, 108, 70, 109, 20, 0], ⟨167, true, (53347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [89, 29, 107, 6, 119, 51, 34], ⟨37, true, (186429/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [90, 30, 108, 7, 78, 51, 49], ⟨78, true, (10073/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [91, 31, 109, 8, 64, 81, 48], ⟨237, true, (230741/1000000)⟩⟩]
def state87 : List Endpoint := [⟨237, true, (230741/1000000)⟩, ⟨78, true, (10073/40000)⟩, ⟨37, true, (186429/500000)⟩, ⟨167, true, (53347/500000)⟩, ⟨169, true, (103029/1000000)⟩, ⟨269, false, (42143/125000)⟩, ⟨178, false, (24717/62500)⟩, ⟨579, true, (5399/50000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [92, 32, 110, 9, 19, 42, 113], ⟨367, true, (23279/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [93, 33, 111, 10, 19, 39, 109], ⟨678, true, (41619/250000)⟩⟩, ⟨.polynomial 91, [73, 122, 28], ⟨14, true, (465171/1000000)⟩⟩, ⟨.polynomial 92, [75, 123, 27], ⟨15, true, (238667/500000)⟩⟩, ⟨.polynomial 49, [125, 5, 12], ⟨58, true, (239373/500000)⟩⟩, ⟨.polynomial 0, [125, 124, 9], ⟨19, true, (289029/1000000)⟩⟩, ⟨.polynomial 74, [76, 122, 32], ⟨124, true, (623217/1000000)⟩⟩, ⟨.polynomial 113, [36, 123, 31], ⟨125, true, (37607/50000)⟩⟩]
def state88 : List Endpoint := [⟨125, true, (37607/50000)⟩, ⟨124, true, (623217/1000000)⟩, ⟨19, true, (289029/1000000)⟩, ⟨58, true, (239373/500000)⟩, ⟨15, true, (238667/500000)⟩, ⟨14, true, (465171/1000000)⟩, ⟨678, true, (41619/250000)⟩, ⟨367, true, (23279/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨125, true, (37607/50000)⟩, ⟨124, true, (623217/1000000)⟩, ⟨19, true, (289029/1000000)⟩, ⟨58, true, (239373/500000)⟩, ⟨15, true, (238667/500000)⟩, ⟨14, true, (465171/1000000)⟩, ⟨678, true, (41619/250000)⟩, ⟨367, true, (23279/100000)⟩, ⟨237, true, (230741/1000000)⟩, ⟨37, true, (186429/500000)⟩, ⟨167, true, (53347/500000)⟩, ⟨169, true, (103029/1000000)⟩, ⟨269, false, (42143/125000)⟩, ⟨178, false, (24717/62500)⟩, ⟨579, true, (5399/50000)⟩, ⟨578, true, (133921/1000000)⟩, ⟨457, true, (27283/250000)⟩, ⟨137, false, (420129/1000000)⟩, ⟨267, false, (86701/250000)⟩, ⟨79, false, (83441/200000)⟩, ⟨478, true, (112299/1000000)⟩, ⟨347, true, (171749/1000000)⟩, ⟨127, false, (551263/1000000)⟩, ⟨168, false, (222993/1000000)⟩, ⟨156, false, (34551/125000)⟩, ⟨268, true, (12101/40000)⟩, ⟨256, false, (69639/125000)⟩, ⟨26, true, (6261/62500)⟩, ⟨569, true, (167231/1000000)⟩, ⟨467, true, (12159/100000)⟩, ⟨567, true, (29327/250000)⟩, ⟨267, true, (5099/20000)⟩, ⟨256, true, (234961/500000)⟩, ⟨179, true, (171259/1000000)⟩, ⟨157, true, (195067/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨345, false, (39689/100000)⟩, ⟨135, false, (432507/500000)⟩, ⟨134, false, (611959/1000000)⟩, ⟨123, true, (122077/250000)⟩, ⟨27, false, (196687/500000)⟩, ⟨25, true, (21709/50000)⟩, ⟨25, false, (289687/500000)⟩, ⟨15, false, (658457/1000000)⟩, ⟨235, false, (347811/500000)⟩, ⟨279, true, (183663/1000000)⟩, ⟨269, true, (192843/1000000)⟩, ⟨345, true, (67493/500000)⟩, ⟨234, true, (29377/200000)⟩, ⟨258, true, (314857/1000000)⟩, ⟨178, true, (10131/62500)⟩, ⟨357, true, (135989/1000000)⟩, ⟨137, true, (68781/250000)⟩, ⟨148, true, (93733/500000)⟩, ⟨358, true, (3031/25000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 57, 64, 65, 66, 67, 68, 69, 70, 71, 73, 77, 81, 82, 85, 86, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 105, [86, 45, 14], ⟨259, true, (384643/1000000)⟩⟩, ⟨.polynomial 93, [86, 32, 11], ⟨127, true, (113661/250000)⟩⟩, ⟨.polynomial 51, [87, 27, 79], ⟨128, true, (19541/40000)⟩⟩, ⟨.polynomial 94, [88, 49, 14], ⟨129, true, (48609/125000)⟩⟩, ⟨.polynomial 95, [55, 56, 38], ⟨135, true, (30309/50000)⟩⟩, ⟨.polynomial 96, [56, 12, 35], ⟨356, true, (486087/1000000)⟩⟩, ⟨.polynomial 52, [22, 85, 40], ⟨145, true, (397199/1000000)⟩⟩, ⟨.polynomial 53, [41, 22, 57], ⟨158, true, (122771/250000)⟩⟩]
def state89 : List Endpoint := [⟨158, true, (122771/250000)⟩, ⟨145, true, (397199/1000000)⟩, ⟨356, true, (486087/1000000)⟩, ⟨135, true, (30309/50000)⟩, ⟨129, true, (48609/125000)⟩, ⟨128, true, (19541/40000)⟩, ⟨127, true, (113661/250000)⟩, ⟨259, true, (384643/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 54, [38, 23, 14], ⟨568, true, (83541/200000)⟩⟩, ⟨.polynomial 76, [48, 58, 96, 9, 73], ⟨235, true, (266517/1000000)⟩⟩, ⟨.polynomial 77, [42, 7, 59, 95, 75], ⟨268, true, (308401/1000000)⟩⟩, ⟨.polynomial 97, [50, 65, 98, 6, 55], ⟨138, true, (166149/1000000)⟩⟩, ⟨.polynomial 78, [59, 0, 95, 7, 50], ⟨358, true, (12877/100000)⟩⟩, ⟨.polynomial 79, [61, 66, 14, 96, 51], ⟨248, true, (139707/1000000)⟩⟩, ⟨.polynomial 5, [98, 94, 97, 7, 50], ⟨148, true, (983/5000)⟩⟩, ⟨.polynomial 6, [19, 101, 105, 15, 57], ⟨157, true, (24669/125000)⟩⟩]
def state90 : List Endpoint := [⟨157, true, (24669/125000)⟩, ⟨148, true, (983/5000)⟩, ⟨248, true, (139707/1000000)⟩, ⟨358, true, (12877/100000)⟩, ⟨138, true, (166149/1000000)⟩, ⟨268, true, (308401/1000000)⟩, ⟨235, true, (266517/1000000)⟩, ⟨568, true, (83541/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 80, [102, 7, 65, 46, 42], ⟨578, true, (68013/500000)⟩⟩, ⟨.polynomial 108, [103, 45, 16, 47, 43], ⟨579, true, (27227/250000)⟩⟩, ⟨.polynomial 8, [19, 100, 103, 102, 87], ⟨146, true, (6003/40000)⟩⟩, ⟨.polynomial 81, [58, 98, 17, 103, 86], ⟨137, true, (280987/1000000)⟩⟩, ⟨.polynomial 9, [20, 102, 105, 15, 89], ⟨156, true, (95701/500000)⟩⟩, ⟨.polynomial 99, [106, 54, 17, 31, 43], ⟨169, true, (26039/250000)⟩⟩, ⟨.polynomial 100, [54, 104, 107, 16, 46], ⟨236, true, (321657/1000000)⟩⟩, ⟨.polynomial 82, [32, 109, 113, 31, 63], ⟨357, true, (1427/10000)⟩⟩]
def state91 : List Endpoint := [⟨357, true, (1427/10000)⟩, ⟨236, true, (321657/1000000)⟩, ⟨169, true, (26039/250000)⟩, ⟨156, true, (95701/500000)⟩, ⟨137, true, (280987/1000000)⟩, ⟨146, true, (6003/40000)⟩, ⟨579, true, (27227/250000)⟩, ⟨578, true, (68013/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 117, [32, 103, 22, 45, 41], ⟨247, true, (47387/200000)⟩⟩, ⟨.polynomial 118, [0, 55, 111, 54, 43], ⟨457, true, (451/4000)⟩⟩, ⟨.polynomial 12, [105, 29, 46, 30, 11, 116, 100], ⟨178, true, (21089/125000)⟩⟩, ⟨.polynomial 13, [27, 115, 105, 54, 26, 116, 90], ⟨56, true, (99931/500000)⟩⟩, ⟨.polynomial 61, [75, 113, 21, 5, 112, 60, 65], ⟨246, true, (50279/125000)⟩⟩, ⟨.polynomial 19, [29, 112, 21, 77, 26, 76, 67], ⟨258, true, (169967/500000)⟩⟩, ⟨.polynomial 115, [34, 111, 108, 39, 32, 6, 47], ⟨59, true, (286369/1000000)⟩⟩, ⟨.polynomial 20, [72, 110, 117, 36, 121, 32, 92], ⟨27, true, (253679/1000000)⟩⟩]
def state92 : List Endpoint := [⟨27, true, (253679/1000000)⟩, ⟨59, true, (286369/1000000)⟩, ⟨258, true, (169967/500000)⟩, ⟨246, true, (50279/125000)⟩, ⟨56, true, (99931/500000)⟩, ⟨178, true, (21089/125000)⟩, ⟨457, true, (451/4000)⟩, ⟨247, true, (47387/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨27, true, (253679/1000000)⟩, ⟨59, true, (286369/1000000)⟩, ⟨258, true, (169967/500000)⟩, ⟨246, true, (50279/125000)⟩, ⟨56, true, (99931/500000)⟩, ⟨178, true, (21089/125000)⟩, ⟨457, true, (451/4000)⟩, ⟨236, true, (321657/1000000)⟩, ⟨169, true, (26039/250000)⟩, ⟨156, true, (95701/500000)⟩, ⟨137, true, (280987/1000000)⟩, ⟨146, true, (6003/40000)⟩, ⟨579, true, (27227/250000)⟩, ⟨578, true, (68013/500000)⟩, ⟨157, true, (24669/125000)⟩, ⟨148, true, (983/5000)⟩, ⟨248, true, (139707/1000000)⟩, ⟨358, true, (12877/100000)⟩, ⟨138, true, (166149/1000000)⟩, ⟨268, true, (308401/1000000)⟩, ⟨235, true, (266517/1000000)⟩, ⟨127, true, (113661/250000)⟩, ⟨125, true, (37607/50000)⟩, ⟨678, true, (41619/250000)⟩, ⟨367, true, (23279/100000)⟩, ⟨37, true, (186429/500000)⟩, ⟨167, true, (53347/500000)⟩, ⟨269, false, (42143/125000)⟩, ⟨178, false, (24717/62500)⟩, ⟨137, false, (420129/1000000)⟩, ⟨79, false, (83441/200000)⟩, ⟨347, true, (171749/1000000)⟩, ⟨168, false, (222993/1000000)⟩, ⟨256, false, (69639/125000)⟩, ⟨569, true, (167231/1000000)⟩, ⟨467, true, (12159/100000)⟩, ⟨567, true, (29327/250000)⟩, ⟨256, true, (234961/500000)⟩, ⟨179, true, (171259/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨135, false, (432507/500000)⟩, ⟨123, true, (122077/250000)⟩, ⟨25, true, (21709/50000)⟩, ⟨15, false, (658457/1000000)⟩, ⟨345, true, (67493/500000)⟩, ⟨234, true, (29377/200000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 30, 32, 38, 39, 41, 42, 44, 45, 49, 51, 53, 55, 58, 60, 61, 62, 64, 65, 67, 69, 71, 73, 75, 79, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 84, [20, 70, 22, 31, 41, 6, 40], ⟨247, true, (6041/25000)⟩⟩, ⟨.polynomial 62, [46, 15, 76, 78, 42, 7, 59], ⟨357, true, (71383/500000)⟩⟩, ⟨.polynomial 110, [76, 78, 18, 75, 80, 13, 34], ⟨234, true, (3991/25000)⟩⟩, ⟨.polynomial 119, [20, 79, 5, 76, 81, 12, 35], ⟨235, true, (275299/1000000)⟩⟩, ⟨.polynomial 101, [1, 18, 48, 25, 0, 74, 33], ⟨245, true, (56401/200000)⟩⟩, ⟨.polynomial 111, [76, 15, 22, 75, 79, 19, 33], ⟨345, true, (8923/62500)⟩⟩, ⟨.polynomial 25, [48, 14, 28, 85, 89, 40, 49], ⟨269, true, (19853/100000)⟩⟩, ⟨.polynomial 27, [3, 45, 29, 79, 48, 19, 47], ⟨279, true, (12303/62500)⟩⟩]
def state93 : List Endpoint := [⟨279, true, (12303/62500)⟩, ⟨269, true, (19853/100000)⟩, ⟨345, true, (8923/62500)⟩, ⟨245, true, (56401/200000)⟩, ⟨235, true, (275299/1000000)⟩, ⟨234, true, (3991/25000)⟩, ⟨357, true, (71383/500000)⟩, ⟨247, true, (6041/25000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 85, [58, 50, 75], ⟨235, false, (138263/200000)⟩⟩, ⟨.polynomial 116, [51, 57, 65], ⟨15, false, (13083/20000)⟩⟩, ⟨.polynomial 63, [57, 14, 43], ⟨25, false, (142791/250000)⟩⟩, ⟨.polynomial 28, [11, 92, 88], ⟨25, true, (439679/1000000)⟩⟩, ⟨.polynomial 64, [59, 91, 39], ⟨29, false, (229029/500000)⟩⟩, ⟨.polynomial 65, [38, 94, 11], ⟨35, true, (38039/62500)⟩⟩, ⟨.polynomial 30, [18, 94, 23], ⟨15, true, (60533/125000)⟩⟩, ⟨.polynomial 86, [96, 45, 61], ⟨59, false, (531719/1000000)⟩⟩]
def state94 : List Endpoint := [⟨59, false, (531719/1000000)⟩, ⟨15, true, (60533/125000)⟩, ⟨35, true, (38039/62500)⟩, ⟨29, false, (229029/500000)⟩, ⟨25, true, (439679/1000000)⟩, ⟨25, false, (142791/250000)⟩, ⟨15, false, (13083/20000)⟩, ⟨235, false, (138263/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 102, [96, 95, 24], ⟨19, true, (72539/250000)⟩⟩, ⟨.polynomial 33, [24, 93, 90], ⟨123, true, (507657/1000000)⟩⟩, ⟨.polynomial 68, [21, 94, 29], ⟨124, true, (645307/1000000)⟩⟩, ⟨.polynomial 34, [56, 95, 28], ⟨125, true, (188581/250000)⟩⟩, ⟨.polynomial 35, [97, 12, 32], ⟨259, true, (99689/250000)⟩⟩, ⟨.polynomial 37, [97, 40, 89], ⟨128, true, (494401/1000000)⟩⟩, ⟨.polynomial 38, [98, 15, 30], ⟨129, true, (197843/500000)⟩⟩, ⟨.polynomial 87, [21, 33, 37], ⟨135, true, (124221/200000)⟩⟩]
def state95 : List Endpoint := [⟨135, true, (124221/200000)⟩, ⟨129, true, (197843/500000)⟩, ⟨128, true, (494401/1000000)⟩, ⟨259, true, (99689/250000)⟩, ⟨125, true, (188581/250000)⟩, ⟨124, true, (645307/1000000)⟩, ⟨123, true, (507657/1000000)⟩, ⟨19, true, (72539/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 70, [22, 48, 60], ⟨356, true, (7701/15625)⟩⟩, ⟨.polynomial 71, [23, 97, 37], ⟨359, true, (172337/500000)⟩⟩, ⟨.polynomial 39, [32, 96, 40], ⟨145, true, (201551/500000)⟩⟩, ⟨.polynomial 112, [33, 62, 63], ⟨456, true, (10989/31250)⟩⟩, ⟨.polynomial 103, [42, 41, 33], ⟨158, true, (50209/100000)⟩⟩, ⟨.polynomial 88, [65, 42, 52], ⟨568, true, (41981/100000)⟩⟩, ⟨.polynomial 89, [30, 69], ⟨28, true, (110371/1000000)⟩⟩, ⟨.polynomial 40, [16], ⟨13, true, (60533/125000)⟩⟩]
def state96 : List Endpoint := [⟨13, true, (60533/125000)⟩, ⟨28, true, (110371/1000000)⟩, ⟨568, true, (41981/100000)⟩, ⟨158, true, (50209/100000)⟩, ⟨456, true, (10989/31250)⟩, ⟨145, true, (201551/500000)⟩, ⟨359, true, (172337/500000)⟩, ⟨356, true, (7701/15625)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨13, true, (60533/125000)⟩, ⟨28, true, (110371/1000000)⟩, ⟨568, true, (41981/100000)⟩, ⟨158, true, (50209/100000)⟩, ⟨456, true, (10989/31250)⟩, ⟨145, true, (201551/500000)⟩, ⟨359, true, (172337/500000)⟩, ⟨356, true, (7701/15625)⟩, ⟨135, true, (124221/200000)⟩, ⟨129, true, (197843/500000)⟩, ⟨128, true, (494401/1000000)⟩, ⟨259, true, (99689/250000)⟩, ⟨125, true, (188581/250000)⟩, ⟨124, true, (645307/1000000)⟩, ⟨123, true, (507657/1000000)⟩, ⟨19, true, (72539/250000)⟩, ⟨59, false, (531719/1000000)⟩, ⟨15, true, (60533/125000)⟩, ⟨35, true, (38039/62500)⟩, ⟨29, false, (229029/500000)⟩, ⟨25, true, (439679/1000000)⟩, ⟨25, false, (142791/250000)⟩, ⟨15, false, (13083/20000)⟩, ⟨235, false, (138263/200000)⟩, ⟨279, true, (12303/62500)⟩, ⟨345, true, (8923/62500)⟩, ⟨245, true, (56401/200000)⟩, ⟨235, true, (275299/1000000)⟩, ⟨234, true, (3991/25000)⟩, ⟨247, true, (6041/25000)⟩, ⟨27, true, (253679/1000000)⟩, ⟨59, true, (286369/1000000)⟩, ⟨258, true, (169967/500000)⟩, ⟨56, true, (99931/500000)⟩, ⟨178, true, (21089/125000)⟩, ⟨236, true, (321657/1000000)⟩, ⟨169, true, (26039/250000)⟩, ⟨137, true, (280987/1000000)⟩, ⟨148, true, (983/5000)⟩, ⟨358, true, (12877/100000)⟩, ⟨138, true, (166149/1000000)⟩, ⟨127, true, (113661/250000)⟩, ⟨167, true, (53347/500000)⟩, ⟨347, true, (171749/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 40, 42, 47, 49, 50, 53, 58, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 41, [5], ⟨134, false, (298449/500000)⟩⟩, ⟨.polynomial 90, [26], ⟨135, false, (53577/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [23, 76, 80, 32, 3, 62], ⟨78, false, (143273/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [24, 77, 81, 33, 21, 30], ⟨357, true, (5757/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [25, 78, 82, 34, 21, 16], ⟨157, true, (201673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [26, 79, 83, 35, 36, 16], ⟨579, true, (22311/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [27, 80, 84, 36, 21, 15, 72], ⟨179, true, (87193/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [66, 43, 83, 84, 27, 19, 18], ⟨256, true, (60611/125000)⟩⟩]
def state97 : List Endpoint := [⟨256, true, (60611/125000)⟩, ⟨179, true, (87193/500000)⟩, ⟨579, true, (22311/200000)⟩, ⟨157, true, (201673/1000000)⟩, ⟨357, true, (5757/40000)⟩, ⟨78, false, (143273/250000)⟩, ⟨135, false, (53577/62500)⟩, ⟨134, false, (298449/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [67, 44, 84, 85, 38, 49, 32], ⟨267, true, (265823/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [68, 45, 85, 86, 87, 4, 3], ⟨567, true, (1203/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [68, 80, 83, 45, 23, 82], ⟨146, true, (38297/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [69, 81, 84, 46, 40, 54, 78], ⟨467, true, (125041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [70, 82, 85, 47, 24, 20], ⟨156, true, (193813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 83, 86, 48, 24, 19, 79], ⟨569, true, (42887/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,8, true⟩, [72, 84, 87, 49, 24, 54], ⟨168, true, (46539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 85, 88, 50, 39, 84, 8], ⟨679, true, (73649/500000)⟩⟩]
def state98 : List Endpoint := [⟨679, true, (73649/500000)⟩, ⟨168, true, (46539/500000)⟩, ⟨569, true, (42887/250000)⟩, ⟨156, true, (193813/1000000)⟩, ⟨467, true, (125041/1000000)⟩, ⟨146, true, (38297/250000)⟩, ⟨567, true, (1203/10000)⟩, ⟨267, true, (265823/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [70, 3, 89, 8, 36, 96], ⟨26, true, (25611/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [71, 4, 90, 9, 44, 31], ⟨236, true, (323781/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [72, 5, 91, 10, 44, 31], ⟨246, true, (202023/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [73, 6, 92, 11, 73], ⟨256, false, (552517/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [74, 7, 93, 12, 74], ⟨126, false, (160629/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [75, 8, 94, 13, 53, 31], ⟨268, true, (64657/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [76, 9, 95, 14, 50, 47, 94], ⟨346, true, (319429/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [77, 10, 96, 15, 79, 28], ⟨146, false, (114177/500000)⟩⟩]
def state99 : List Endpoint := [⟨146, false, (114177/500000)⟩, ⟨346, true, (319429/1000000)⟩, ⟨268, true, (64657/200000)⟩, ⟨126, false, (160629/1000000)⟩, ⟨256, false, (552517/1000000)⟩, ⟨246, true, (202023/500000)⟩, ⟨236, true, (323781/1000000)⟩, ⟨26, true, (25611/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [78, 11, 97, 16, 78], ⟨156, false, (130721/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,8, false⟩, [79, 12, 98, 17, 78, 28], ⟨168, false, (205809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [80, 21, 67, 100, 54, 51, 98], ⟨347, true, (179957/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,9, false⟩, [7, 17, 18, 101, 46, 43, 103], ⟨79, false, (12829/31250)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,1, false⟩, [8, 18, 19, 102, 82, 7], ⟨127, false, (542343/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,6, false⟩, [9, 19, 20, 103, 9], ⟨267, false, (339217/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [10, 20, 21, 104, 44, 28, 100], ⟨137, false, (40011/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [11, 21, 22, 105, 57, 35], ⟨457, true, (12059/100000)⟩⟩]
def state100 : List Endpoint := [⟨457, true, (12059/100000)⟩, ⟨137, false, (40011/100000)⟩, ⟨267, false, (339217/1000000)⟩, ⟨127, false, (542343/1000000)⟩, ⟨79, false, (12829/31250)⟩, ⟨347, true, (179957/1000000)⟩, ⟨168, false, (205809/1000000)⟩, ⟨156, false, (130721/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 5,8, true⟩, [12, 22, 23, 106, 64, 34], ⟨578, true, (36169/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [13, 23, 24, 107, 44, 19], ⟨579, true, (7231/62500)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [14, 24, 25, 108, 107, 9], ⟨167, false, (140263/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,8, true⟩, [15, 25, 26, 109, 45, 84, 20], ⟨178, false, (95327/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, true⟩, [7, 78, 27, 109, 56, 58, 114], ⟨56, false, (77711/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [8, 79, 28, 110, 46, 30], ⟨169, true, (21549/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [89, 4, 107, 34, 38, 55, 53], ⟨17, true, (171977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [90, 5, 108, 35, 109, 26, 1], ⟨167, true, (108269/1000000)⟩⟩]
def state101 : List Endpoint := [⟨167, true, (108269/1000000)⟩, ⟨17, true, (171977/500000)⟩, ⟨169, true, (21549/200000)⟩, ⟨56, false, (77711/250000)⟩, ⟨178, false, (95327/250000)⟩, ⟨167, false, (140263/1000000)⟩, ⟨579, true, (7231/62500)⟩, ⟨578, true, (36169/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨167, true, (108269/1000000)⟩, ⟨17, true, (171977/500000)⟩, ⟨169, true, (21549/200000)⟩, ⟨56, false, (77711/250000)⟩, ⟨178, false, (95327/250000)⟩, ⟨167, false, (140263/1000000)⟩, ⟨579, true, (7231/62500)⟩, ⟨578, true, (36169/250000)⟩, ⟨457, true, (12059/100000)⟩, ⟨137, false, (40011/100000)⟩, ⟨267, false, (339217/1000000)⟩, ⟨79, false, (12829/31250)⟩, ⟨347, true, (179957/1000000)⟩, ⟨168, false, (205809/1000000)⟩, ⟨156, false, (130721/500000)⟩, ⟨146, false, (114177/500000)⟩, ⟨346, true, (319429/1000000)⟩, ⟨268, true, (64657/200000)⟩, ⟨256, false, (552517/1000000)⟩, ⟨246, true, (202023/500000)⟩, ⟨236, true, (323781/1000000)⟩, ⟨26, true, (25611/250000)⟩, ⟨679, true, (73649/500000)⟩, ⟨168, true, (46539/500000)⟩, ⟨569, true, (42887/250000)⟩, ⟨156, true, (193813/1000000)⟩, ⟨467, true, (125041/1000000)⟩, ⟨146, true, (38297/250000)⟩, ⟨567, true, (1203/10000)⟩, ⟨267, true, (265823/1000000)⟩, ⟨256, true, (60611/125000)⟩, ⟨179, true, (87193/500000)⟩, ⟨157, true, (201673/1000000)⟩, ⟨357, true, (5757/40000)⟩, ⟨78, false, (143273/250000)⟩, ⟨135, false, (53577/62500)⟩, ⟨134, false, (298449/500000)⟩, ⟨13, true, (60533/125000)⟩, ⟨356, true, (7701/15625)⟩, ⟨123, true, (507657/1000000)⟩, ⟨35, true, (38039/62500)⟩, ⟨25, true, (439679/1000000)⟩, ⟨25, false, (142791/250000)⟩, ⟨15, false, (13083/20000)⟩, ⟨235, false, (138263/200000)⟩, ⟨279, true, (12303/62500)⟩, ⟨345, true, (8923/62500)⟩, ⟨245, true, (56401/200000)⟩, ⟨235, true, (275299/1000000)⟩, ⟨234, true, (3991/25000)⟩, ⟨56, true, (99931/500000)⟩, ⟨178, true, (21089/125000)⟩, ⟨137, true, (280987/1000000)⟩, ⟨148, true, (983/5000)⟩, ⟨358, true, (12877/100000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 47, 54, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 73, 74, 77, 78, 79, 84, 85, 86, 87, 88, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 32, 75, 8, 87, 40, 37], ⟨37, true, (380667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 33, 76, 9, 50, 49, 40], ⟨237, true, (15881/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 34, 77, 10, 18, 40, 80], ⟨367, true, (30179/125000)⟩⟩, ⟨.polynomial 92, [53, 88, 28], ⟨15, true, (19467/40000)⟩⟩, ⟨.polynomial 0, [89, 88, 6], ⟨19, true, (58749/200000)⟩⟩, ⟨.polynomial 50, [25, 86, 83], ⟨123, true, (509781/1000000)⟩⟩, ⟨.polynomial 74, [25, 87, 33], ⟨124, true, (325117/500000)⟩⟩, ⟨.polynomial 113, [37, 88, 32], ⟨125, true, (771701/1000000)⟩⟩]
def state102 : List Endpoint := [⟨125, true, (771701/1000000)⟩, ⟨124, true, (325117/500000)⟩, ⟨123, true, (509781/1000000)⟩, ⟨19, true, (58749/200000)⟩, ⟨15, true, (19467/40000)⟩, ⟨367, true, (30179/125000)⟩, ⟨237, true, (15881/62500)⟩, ⟨37, true, (380667/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 105, [90, 53, 14], ⟨259, true, (50693/125000)⟩⟩, ⟨.polynomial 93, [90, 38, 9], ⟨127, true, (116773/250000)⟩⟩, ⟨.polynomial 51, [91, 27, 33], ⟨128, true, (509363/1000000)⟩⟩, ⟨.polynomial 95, [44, 63, 43], ⟨135, true, (125317/200000)⟩⟩, ⟨.polynomial 96, [45, 9, 40], ⟨356, true, (505657/1000000)⟩⟩, ⟨.polynomial 52, [21, 88, 45], ⟨145, true, (415263/1000000)⟩⟩, ⟨.polynomial 53, [46, 21, 65], ⟨158, true, (515061/1000000)⟩⟩, ⟨.polynomial 2, [64, 7, 9, 62, 79], ⟨235, true, (304571/1000000)⟩⟩]
def state103 : List Endpoint := [⟨235, true, (304571/1000000)⟩, ⟨158, true, (515061/1000000)⟩, ⟨145, true, (415263/1000000)⟩, ⟨356, true, (505657/1000000)⟩, ⟨135, true, (125317/200000)⟩, ⟨128, true, (509363/1000000)⟩, ⟨127, true, (116773/250000)⟩, ⟨259, true, (50693/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 97, [10, 70, 99, 4, 60], ⟨138, true, (11203/62500)⟩⟩, ⟨.polynomial 78, [63, 0, 96, 5, 53], ⟨358, true, (70249/500000)⟩⟩, ⟨.polynomial 79, [67, 71, 11, 97, 54], ⟨248, true, (15389/100000)⟩⟩, ⟨.polynomial 6, [15, 101, 105, 11, 61], ⟨157, true, (40979/200000)⟩⟩, ⟨.polynomial 58, [57, 95, 21, 100, 29], ⟨14, true, (492371/1000000)⟩⟩, ⟨.polynomial 59, [15, 7, 13, 101, 85], ⟨135, true, (630519/1000000)⟩⟩, ⟨.polynomial 8, [15, 100, 103, 102, 88], ⟨146, true, (76941/500000)⟩⟩, ⟨.polynomial 81, [17, 98, 13, 103, 87], ⟨137, true, (14477/50000)⟩⟩]
def state104 : List Endpoint := [⟨137, true, (14477/50000)⟩, ⟨146, true, (76941/500000)⟩, ⟨135, true, (630519/1000000)⟩, ⟨14, true, (492371/1000000)⟩, ⟨157, true, (40979/200000)⟩, ⟨248, true, (15389/100000)⟩, ⟨358, true, (70249/500000)⟩, ⟨138, true, (11203/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 9, [16, 102, 105, 2, 90], ⟨156, true, (49397/250000)⟩⟩, ⟨.polynomial 10, [110, 49, 109, 0, 28], ⟨169, true, (2761/25000)⟩⟩, ⟨.polynomial 100, [56, 104, 107, 13, 40], ⟨236, true, (88089/250000)⟩⟩, ⟨.polynomial 120, [26, 102, 28, 39, 36], ⟨47, true, (12159/50000)⟩⟩, ⟨.polynomial 117, [26, 103, 18, 40, 37], ⟨247, true, (33643/125000)⟩⟩, ⟨.polynomial 121, [27, 57, 111, 26, 39], ⟨357, true, (156303/1000000)⟩⟩, ⟨.polynomial 122, [28, 61, 20, 107, 39], ⟨279, true, (43863/200000)⟩⟩, ⟨.polynomial 118, [2, 59, 113, 57, 41], ⟨457, true, (12973/100000)⟩⟩]
def state105 : List Endpoint := [⟨457, true, (12973/100000)⟩, ⟨279, true, (43863/200000)⟩, ⟨357, true, (156303/1000000)⟩, ⟨247, true, (33643/125000)⟩, ⟨47, true, (12159/50000)⟩, ⟨236, true, (88089/250000)⟩, ⟨169, true, (2761/25000)⟩, ⟨156, true, (49397/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨457, true, (12973/100000)⟩, ⟨279, true, (43863/200000)⟩, ⟨357, true, (156303/1000000)⟩, ⟨47, true, (12159/50000)⟩, ⟨236, true, (88089/250000)⟩, ⟨169, true, (2761/25000)⟩, ⟨156, true, (49397/250000)⟩, ⟨137, true, (14477/50000)⟩, ⟨146, true, (76941/500000)⟩, ⟨14, true, (492371/1000000)⟩, ⟨157, true, (40979/200000)⟩, ⟨248, true, (15389/100000)⟩, ⟨358, true, (70249/500000)⟩, ⟨235, true, (304571/1000000)⟩, ⟨158, true, (515061/1000000)⟩, ⟨128, true, (509363/1000000)⟩, ⟨127, true, (116773/250000)⟩, ⟨259, true, (50693/125000)⟩, ⟨125, true, (771701/1000000)⟩, ⟨124, true, (325117/500000)⟩, ⟨123, true, (509781/1000000)⟩, ⟨19, true, (58749/200000)⟩, ⟨15, true, (19467/40000)⟩, ⟨367, true, (30179/125000)⟩, ⟨37, true, (380667/1000000)⟩, ⟨167, true, (108269/1000000)⟩, ⟨178, false, (95327/250000)⟩, ⟨167, false, (140263/1000000)⟩, ⟨137, false, (40011/100000)⟩, ⟨267, false, (339217/1000000)⟩, ⟨79, false, (12829/31250)⟩, ⟨347, true, (179957/1000000)⟩, ⟨168, false, (205809/1000000)⟩, ⟨146, false, (114177/500000)⟩, ⟨256, false, (552517/1000000)⟩, ⟨26, true, (25611/250000)⟩, ⟨679, true, (73649/500000)⟩, ⟨569, true, (42887/250000)⟩, ⟨467, true, (125041/1000000)⟩, ⟨567, true, (1203/10000)⟩, ⟨256, true, (60611/125000)⟩, ⟨179, true, (87193/500000)⟩, ⟨78, false, (143273/250000)⟩, ⟨135, false, (53577/62500)⟩, ⟨134, false, (298449/500000)⟩, ⟨25, true, (439679/1000000)⟩, ⟨15, false, (13083/20000)⟩, ⟨345, true, (8923/62500)⟩, ⟨234, true, (3991/25000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 36, 37, 41, 42, 43, 44, 45, 47, 50, 53, 54, 56, 58, 60, 62, 63, 66, 67, 68, 73, 75, 78, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 123, [76, 36, 1, 39, 29], ⟨579, true, (118161/1000000)⟩⟩, ⟨.polynomial 13, [19, 79, 69, 36, 18, 80, 56], ⟨56, true, (103383/500000)⟩⟩, ⟨.polynomial 19, [20, 75, 16, 50, 17, 49, 46], ⟨258, true, (379819/1000000)⟩⟩, ⟨.polynomial 115, [25, 74, 71, 27, 24, 5, 31], ⟨59, true, (316353/1000000)⟩⟩, ⟨.polynomial 20, [49, 73, 80, 13, 84, 23, 58], ⟨27, true, (263629/1000000)⟩⟩, ⟨.polynomial 84, [18, 74, 23, 36, 25, 5, 48], ⟨247, true, (4253/15625)⟩⟩, ⟨.polynomial 62, [54, 16, 80, 82, 26, 6, 64], ⟨357, true, (3193/20000)⟩⟩, ⟨.polynomial 124, [55, 32, 38, 82, 1, 79, 40], ⟨237, true, (259833/1000000)⟩⟩]
def state106 : List Endpoint := [⟨237, true, (259833/1000000)⟩, ⟨357, true, (3193/20000)⟩, ⟨247, true, (4253/15625)⟩, ⟨27, true, (263629/1000000)⟩, ⟨59, true, (316353/1000000)⟩, ⟨258, true, (379819/1000000)⟩, ⟨56, true, (103383/500000)⟩, ⟨579, true, (118161/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 110, [81, 83, 19, 80, 85, 16, 40], ⟨234, true, (90549/500000)⟩⟩, ⟨.polynomial 119, [21, 84, 6, 81, 86, 15, 41], ⟨235, true, (324403/1000000)⟩⟩, ⟨.polynomial 125, [2, 15, 81, 85, 11, 82, 37], ⟨239, true, (25729/62500)⟩⟩, ⟨.polynomial 101, [2, 21, 58, 27, 1, 80, 39], ⟨245, true, (334811/1000000)⟩⟩, ⟨.polynomial 126, [69, 40, 3, 53, 1, 81, 28], ⟨349, false, (601227/1000000)⟩⟩, ⟨.polynomial 111, [83, 20, 25, 82, 86, 23, 39], ⟨345, true, (77429/500000)⟩⟩, ⟨.polynomial 25, [59, 19, 32, 92, 96, 51, 60], ⟨269, true, (208331/1000000)⟩⟩, ⟨.polynomial 27, [5, 56, 33, 86, 35, 14, 58], ⟨279, true, (109991/500000)⟩⟩]
def state107 : List Endpoint := [⟨279, true, (109991/500000)⟩, ⟨269, true, (208331/1000000)⟩, ⟨345, true, (77429/500000)⟩, ⟨349, false, (601227/1000000)⟩, ⟨245, true, (334811/1000000)⟩, ⟨239, true, (25729/62500)⟩, ⟨235, true, (324403/1000000)⟩, ⟨234, true, (90549/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨279, true, (109991/500000)⟩, ⟨269, true, (208331/1000000)⟩, ⟨345, true, (77429/500000)⟩, ⟨349, false, (601227/1000000)⟩, ⟨245, true, (334811/1000000)⟩, ⟨235, true, (324403/1000000)⟩, ⟨234, true, (90549/500000)⟩, ⟨357, true, (3193/20000)⟩, ⟨247, true, (4253/15625)⟩, ⟨27, true, (263629/1000000)⟩, ⟨59, true, (316353/1000000)⟩, ⟨56, true, (103383/500000)⟩, ⟨579, true, (118161/1000000)⟩, ⟨457, true, (12973/100000)⟩, ⟨47, true, (12159/50000)⟩, ⟨236, true, (88089/250000)⟩, ⟨169, true, (2761/25000)⟩, ⟨156, true, (49397/250000)⟩, ⟨137, true, (14477/50000)⟩, ⟨157, true, (40979/200000)⟩, ⟨358, true, (70249/500000)⟩, ⟨127, true, (116773/250000)⟩, ⟨367, true, (30179/125000)⟩, ⟨37, true, (380667/1000000)⟩, ⟨167, true, (108269/1000000)⟩, ⟨79, false, (12829/31250)⟩, ⟨256, false, (552517/1000000)⟩, ⟨467, true, (125041/1000000)⟩, ⟨567, true, (1203/10000)⟩, ⟨256, true, (60611/125000)⟩, ⟨78, false, (143273/250000)⟩, ⟨25, true, (439679/1000000)⟩, ⟨579, false, (103757/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 26, 28, 32, 39, 40, 41, 46, 50, 54, 55, 56, 58, 61, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 85, [36, 31, 49], ⟨235, false, (85727/125000)⟩⟩, ⟨.polynomial 116, [32, 35, 40], ⟨15, false, (648651/1000000)⟩⟩, ⟨.polynomial 63, [35, 13, 28], ⟨25, false, (111933/200000)⟩⟩, ⟨.polynomial 28, [12, 65, 61], ⟨25, true, (449629/1000000)⟩⟩, ⟨.polynomial 65, [27, 66, 11], ⟨35, true, (633317/1000000)⟩⟩, ⟨.polynomial 30, [16, 66, 22], ⟨15, true, (248677/500000)⟩⟩, ⟨.polynomial 86, [68, 31, 38], ⟨59, false, (262521/500000)⟩⟩, ⟨.polynomial 102, [68, 67, 23], ⟨19, true, (7411/25000)⟩⟩]
def state108 : List Endpoint := [⟨19, true, (7411/25000)⟩, ⟨59, false, (262521/500000)⟩, ⟨15, true, (248677/500000)⟩, ⟨35, true, (633317/1000000)⟩, ⟨25, true, (449629/1000000)⟩, ⟨25, false, (111933/200000)⟩, ⟨15, false, (648651/1000000)⟩, ⟨235, false, (85727/125000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 33, [23, 65, 62], ⟨123, true, (134589/250000)⟩⟩, ⟨.polynomial 34, [38, 66, 26], ⟨125, true, (193869/250000)⟩⟩, ⟨.polynomial 35, [68, 10, 22], ⟨259, true, (431143/1000000)⟩⟩, ⟨.polynomial 38, [68, 12, 27], ⟨129, true, (411771/1000000)⟩⟩, ⟨.polynomial 127, [14, 15, 47], ⟨359, false, (695369/1000000)⟩⟩, ⟨.polynomial 87, [20, 31, 32], ⟨135, true, (130817/200000)⟩⟩, ⟨.polynomial 70, [21, 36, 42], ⟨356, true, (260691/500000)⟩⟩, ⟨.polynomial 71, [22, 68, 27], ⟨359, true, (370811/1000000)⟩⟩]
def state109 : List Endpoint := [⟨359, true, (370811/1000000)⟩, ⟨356, true, (260691/500000)⟩, ⟨135, true, (130817/200000)⟩, ⟨359, false, (695369/1000000)⟩, ⟨129, true, (411771/1000000)⟩, ⟨259, true, (431143/1000000)⟩, ⟨125, true, (193869/250000)⟩, ⟨123, true, (134589/250000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 39, [29, 67, 35], ⟨145, true, (3421/8000)⟩⟩, ⟨.polynomial 112, [30, 44, 45], ⟨456, true, (375071/1000000)⟩⟩, ⟨.polynomial 89, [27, 48], ⟨28, true, (57971/500000)⟩⟩, ⟨.polynomial 40, [13], ⟨13, true, (248677/500000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (4579/8000)⟩⟩, ⟨.polynomial 90, [23], ⟨135, false, (422571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [19, 80, 84, 31, 3, 66], ⟨78, false, (565933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [20, 81, 85, 32, 86, 29, 25], ⟨347, true, (180493/1000000)⟩⟩]
def state110 : List Endpoint := [⟨347, true, (180493/1000000)⟩, ⟨78, false, (565933/1000000)⟩, ⟨135, false, (422571/500000)⟩, ⟨134, false, (4579/8000)⟩, ⟨13, true, (248677/500000)⟩, ⟨28, true, (57971/500000)⟩, ⟨456, true, (375071/1000000)⟩, ⟨145, true, (3421/8000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [21, 82, 86, 33, 18, 14], ⟨157, true, (211507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [22, 83, 87, 34, 35, 14], ⟨579, true, (31053/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [23, 84, 88, 35, 18, 14, 76], ⟨179, true, (2809/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [70, 43, 87, 88, 23, 17, 16], ⟨256, true, (25487/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [71, 44, 88, 89, 37, 49, 28], ⟨267, true, (8879/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [72, 45, 89, 90, 91, 4, 3], ⟨567, true, (62563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [72, 84, 87, 45, 38, 6, 81], ⟨467, true, (65289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [73, 85, 88, 46, 21, 17], ⟨156, true, (201441/1000000)⟩⟩]
def state111 : List Endpoint := [⟨156, true, (201441/1000000)⟩, ⟨467, true, (65289/500000)⟩, ⟨567, true, (62563/500000)⟩, ⟨267, true, (8879/31250)⟩, ⟨256, true, (25487/50000)⟩, ⟨179, true, (2809/15625)⟩, ⟨579, true, (31053/250000)⟩, ⟨157, true, (211507/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [74, 86, 89, 47, 21, 16, 82], ⟨569, true, (89897/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 87, 90, 48, 33, 86, 6], ⟨679, true, (157221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,2, false⟩, [73, 2, 91, 6, 30, 98], ⟨26, true, (1063/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,3, false⟩, [74, 3, 92, 7, 71, 30, 15], ⟨36, true, (302037/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [75, 4, 93, 8, 41, 27], ⟨236, true, (181449/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [76, 5, 94, 9, 76], ⟨256, false, (544889/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [77, 6, 95, 10, 77], ⟨126, false, (128149/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 7, 96, 11, 45, 41, 95], ⟨346, true, (335433/1000000)⟩⟩]
def state112 : List Endpoint := [⟨346, true, (335433/1000000)⟩, ⟨126, false, (128149/1000000)⟩, ⟨256, false, (544889/1000000)⟩, ⟨236, true, (181449/500000)⟩, ⟨36, true, (302037/1000000)⟩, ⟨26, true, (1063/10000)⟩, ⟨679, true, (157221/1000000)⟩, ⟨569, true, (89897/500000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨346, true, (335433/1000000)⟩, ⟨126, false, (128149/1000000)⟩, ⟨256, false, (544889/1000000)⟩, ⟨236, true, (181449/500000)⟩, ⟨36, true, (302037/1000000)⟩, ⟨26, true, (1063/10000)⟩, ⟨679, true, (157221/1000000)⟩, ⟨569, true, (89897/500000)⟩, ⟨156, true, (201441/1000000)⟩, ⟨467, true, (65289/500000)⟩, ⟨567, true, (62563/500000)⟩, ⟨267, true, (8879/31250)⟩, ⟨256, true, (25487/50000)⟩, ⟨179, true, (2809/15625)⟩, ⟨157, true, (211507/1000000)⟩, ⟨78, false, (565933/1000000)⟩, ⟨135, false, (422571/500000)⟩, ⟨134, false, (4579/8000)⟩, ⟨13, true, (248677/500000)⟩, ⟨456, true, (375071/1000000)⟩, ⟨356, true, (260691/500000)⟩, ⟨359, false, (695369/1000000)⟩, ⟨129, true, (411771/1000000)⟩, ⟨259, true, (431143/1000000)⟩, ⟨125, true, (193869/250000)⟩, ⟨123, true, (134589/250000)⟩, ⟨19, true, (7411/25000)⟩, ⟨59, false, (262521/500000)⟩, ⟨15, true, (248677/500000)⟩, ⟨35, true, (633317/1000000)⟩, ⟨25, true, (449629/1000000)⟩, ⟨15, false, (648651/1000000)⟩, ⟨235, false, (85727/125000)⟩, ⟨279, true, (109991/500000)⟩, ⟨269, true, (208331/1000000)⟩, ⟨345, true, (77429/500000)⟩, ⟨245, true, (334811/1000000)⟩, ⟨235, true, (324403/1000000)⟩, ⟨234, true, (90549/500000)⟩, ⟨56, true, (103383/500000)⟩, ⟨47, true, (12159/50000)⟩, ⟨137, true, (14477/50000)⟩, ⟨358, true, (70249/500000)⟩, ⟨127, true, (116773/250000)⟩, ⟨167, true, (108269/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 51, 54, 58, 60, 61, 64, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [49, 8, 65, 12, 49], ⟨156, false, (23659/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 15, 44, 67, 39, 36, 65], ⟨347, true, (96633/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,5, true⟩, [4, 12, 13, 68, 4], ⟨257, false, (27127/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,1, false⟩, [5, 13, 14, 69, 52, 4], ⟨127, false, (65651/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,5, false⟩, [6, 14, 15, 70, 41, 24], ⟨357, true, (81741/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,5, false⟩, [7, 15, 16, 71, 41, 24], ⟨457, true, (1409/10000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,1, false⟩, [8, 16, 17, 72, 30, 14], ⟨157, true, (106229/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [9, 17, 18, 73, 30, 14], ⟨579, true, (32423/250000)⟩⟩]
def state113 : List Endpoint := [⟨579, true, (32423/250000)⟩, ⟨157, true, (106229/500000)⟩, ⟨457, true, (1409/10000)⟩, ⟨357, true, (81741/500000)⟩, ⟨127, false, (65651/125000)⟩, ⟨257, false, (27127/200000)⟩, ⟨347, true, (96633/500000)⟩, ⟨156, false, (23659/100000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [10, 18, 19, 74, 73, 7], ⟨167, false, (30131/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, true⟩, [5, 53, 20, 74, 39, 40, 79], ⟨56, false, (7273/25000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, true⟩, [6, 54, 21, 75, 59, 7], ⟨256, false, (541701/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, true⟩, [7, 55, 22, 76, 59, 44], ⟨269, false, (39507/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [8, 56, 23, 77, 34, 25], ⟨169, true, (116717/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 5, 74, 8, 31, 41, 39], ⟨17, true, (180391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,6, true⟩, [35, 6, 75, 9, 18, 53, 82], ⟨67, true, (73601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [36, 7, 76, 10, 40, 39, 37], ⟨127, true, (242011/500000)⟩⟩]
def state114 : List Endpoint := [⟨127, true, (242011/500000)⟩, ⟨67, true, (73601/500000)⟩, ⟨17, true, (180391/500000)⟩, ⟨169, true, (116717/1000000)⟩, ⟨269, false, (39507/125000)⟩, ⟨256, false, (541701/1000000)⟩, ⟨56, false, (7273/25000)⟩, ⟨167, false, (30131/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [37, 8, 77, 11, 78, 24, 3], ⟨167, true, (113079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 10, 76, 11, 88, 46, 35], ⟨37, true, (98853/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [65, 11, 77, 12, 56, 55, 43], ⟨237, true, (73789/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [66, 12, 78, 13, 19, 39, 81], ⟨367, true, (5133/20000)⟩⟩, ⟨.polynomial 48, [2, 90, 15], ⟨35, true, (325947/500000)⟩⟩, ⟨.polynomial 104, [61, 91, 15], ⟨45, true, (11927/25000)⟩⟩, ⟨.polynomial 92, [61, 91, 30], ⟨15, true, (501207/1000000)⟩⟩, ⟨.polynomial 50, [26, 88, 85], ⟨123, true, (274449/500000)⟩⟩]
def state115 : List Endpoint := [⟨123, true, (274449/500000)⟩, ⟨15, true, (501207/1000000)⟩, ⟨45, true, (11927/25000)⟩, ⟨35, true, (325947/500000)⟩, ⟨367, true, (5133/20000)⟩, ⟨237, true, (73789/250000)⟩, ⟨37, true, (98853/250000)⟩, ⟨167, true, (113079/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 113, [36, 89, 32], ⟨125, true, (804181/1000000)⟩⟩, ⟨.polynomial 128, [74, 91, 9], ⟨157, false, (65577/250000)⟩⟩, ⟨.polynomial 105, [92, 59, 18], ⟨259, true, (221337/500000)⟩⟩, ⟨.polynomial 93, [92, 38, 10], ⟨127, true, (490207/1000000)⟩⟩, ⟨.polynomial 93, [24, 93, 11], ⟨267, false, (319129/1000000)⟩⟩, ⟨.polynomial 94, [94, 63, 16], ⟨129, true, (6532/15625)⟩⟩, ⟨.polynomial 95, [25, 71, 23], ⟨135, true, (16637/25000)⟩⟩, ⟨.polynomial 52, [25, 90, 24], ⟨145, true, (223179/500000)⟩⟩]
def state116 : List Endpoint := [⟨145, true, (223179/500000)⟩, ⟨135, true, (16637/25000)⟩, ⟨129, true, (6532/15625)⟩, ⟨267, false, (319129/1000000)⟩, ⟨127, true, (490207/1000000)⟩, ⟨259, true, (221337/500000)⟩, ⟨157, false, (65577/250000)⟩, ⟨125, true, (804181/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨145, true, (223179/500000)⟩, ⟨135, true, (16637/25000)⟩, ⟨129, true, (6532/15625)⟩, ⟨267, false, (319129/1000000)⟩, ⟨127, true, (490207/1000000)⟩, ⟨259, true, (221337/500000)⟩, ⟨157, false, (65577/250000)⟩, ⟨125, true, (804181/1000000)⟩, ⟨123, true, (274449/500000)⟩, ⟨15, true, (501207/1000000)⟩, ⟨45, true, (11927/25000)⟩, ⟨35, true, (325947/500000)⟩, ⟨367, true, (5133/20000)⟩, ⟨237, true, (73789/250000)⟩, ⟨37, true, (98853/250000)⟩, ⟨167, true, (113079/1000000)⟩, ⟨67, true, (73601/500000)⟩, ⟨17, true, (180391/500000)⟩, ⟨269, false, (39507/125000)⟩, ⟨256, false, (541701/1000000)⟩, ⟨56, false, (7273/25000)⟩, ⟨167, false, (30131/250000)⟩, ⟨127, false, (65651/125000)⟩, ⟨347, true, (96633/500000)⟩, ⟨346, true, (335433/1000000)⟩, ⟨26, true, (1063/10000)⟩, ⟨679, true, (157221/1000000)⟩, ⟨569, true, (89897/500000)⟩, ⟨156, true, (201441/1000000)⟩, ⟨467, true, (65289/500000)⟩, ⟨567, true, (62563/500000)⟩, ⟨267, true, (8879/31250)⟩, ⟨256, true, (25487/50000)⟩, ⟨179, true, (2809/15625)⟩, ⟨78, false, (565933/1000000)⟩, ⟨135, false, (422571/500000)⟩, ⟨134, false, (4579/8000)⟩, ⟨59, false, (262521/500000)⟩, ⟨15, false, (648651/1000000)⟩, ⟨235, false, (85727/125000)⟩, ⟨345, true, (77429/500000)⟩, ⟨245, true, (334811/1000000)⟩, ⟨234, true, (90549/500000)⟩, ⟨137, true, (14477/50000)⟩, ⟨358, true, (70249/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 28, 30, 32, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 59, 63, 64, 67, 68, 70, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 2, [42, 7, 8, 41, 50], ⟨235, true, (375829/1000000)⟩⟩, ⟨.polynomial 97, [9, 45, 68, 2, 40], ⟨138, true, (20269/100000)⟩⟩, ⟨.polynomial 78, [42, 0, 65, 3, 38], ⟨358, true, (81483/500000)⟩⟩, ⟨.polynomial 6, [12, 69, 73, 10, 9], ⟨25, true, (231409/500000)⟩⟩, ⟨.polynomial 129, [15, 64, 14, 1, 57], ⟨345, true, (9867/62500)⟩⟩, ⟨.polynomial 130, [4, 5, 12, 0, 40], ⟨245, true, (43589/125000)⟩⟩, ⟨.polynomial 56, [13, 36, 72, 34, 25], ⟨157, true, (220339/1000000)⟩⟩, ⟨.polynomial 131, [76, 50, 24, 69, 28], ⟨13, true, (31363/62500)⟩⟩]
def state117 : List Endpoint := [⟨13, true, (31363/62500)⟩, ⟨157, true, (220339/1000000)⟩, ⟨245, true, (43589/125000)⟩, ⟨345, true, (9867/62500)⟩, ⟨25, true, (231409/500000)⟩, ⟨358, true, (81483/500000)⟩, ⟨138, true, (20269/100000)⟩, ⟨235, true, (375829/1000000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 59, [16, 8, 15, 72, 43], ⟨124, true, (142061/200000)⟩⟩, ⟨.polynomial 8, [0, 71, 74, 73, 61], ⟨146, true, (162347/1000000)⟩⟩, ⟨.polynomial 81, [18, 69, 14, 74, 60], ⟨137, true, (152671/500000)⟩⟩, ⟨.polynomial 132, [76, 0, 15, 73, 32], ⟨123, true, (613869/1000000)⟩⟩, ⟨.polynomial 132, [64, 33, 16, 74, 77], ⟨137, false, (45639/125000)⟩⟩, ⟨.polynomial 133, [1, 46, 15, 2, 35], ⟨139, true, (226583/500000)⟩⟩, ⟨.polynomial 134, [64, 35, 79, 73, 18], ⟨146, false, (39571/200000)⟩⟩, ⟨.polynomial 135, [22, 30, 80, 8, 37], ⟨156, true, (106079/500000)⟩⟩]
def state118 : List Endpoint := [⟨156, true, (106079/500000)⟩, ⟨146, false, (39571/200000)⟩, ⟨139, true, (226583/500000)⟩, ⟨137, false, (45639/125000)⟩, ⟨123, true, (613869/1000000)⟩, ⟨137, true, (152671/500000)⟩, ⟨146, true, (162347/1000000)⟩, ⟨124, true, (142061/200000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 99, [81, 49, 18, 31, 38], ⟨169, true, (1523/12500)⟩⟩, ⟨.polynomial 136, [7, 10, 76, 1, 38], ⟨145, true, (230253/500000)⟩⟩, ⟨.polynomial 137, [8, 51, 77, 1, 39], ⟨149, true, (13447/40000)⟩⟩, ⟨.polynomial 138, [44, 46, 87, 51, 37], ⟨56, true, (105231/500000)⟩⟩, ⟨.polynomial 138, [45, 47, 88, 52, 40], ⟨269, true, (114323/500000)⟩⟩, ⟨.polynomial 139, [90, 33, 37, 83, 42], ⟨36, true, (38953/125000)⟩⟩, ⟨.polynomial 140, [87, 34, 53, 84, 43], ⟨236, true, (1304/3125)⟩⟩, ⟨.polynomial 141, [55, 38, 88, 53, 26], ⟨156, true, (217083/1000000)⟩⟩]
def state119 : List Endpoint := [⟨156, true, (217083/1000000)⟩, ⟨236, true, (1304/3125)⟩, ⟨36, true, (38953/125000)⟩, ⟨269, true, (114323/500000)⟩, ⟨56, true, (105231/500000)⟩, ⟨149, true, (13447/40000)⟩, ⟨145, true, (230253/500000)⟩, ⟨169, true, (1523/12500)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 142, [89, 50, 3, 39, 27], ⟨169, true, (63417/500000)⟩⟩, ⟨.polynomial 143, [95, 29, 42, 91, 31], ⟨27, true, (301713/1000000)⟩⟩, ⟨.polynomial 120, [40, 85, 43, 49, 13], ⟨47, true, (291691/1000000)⟩⟩, ⟨.polynomial 117, [40, 86, 31, 50, 14], ⟨247, true, (41833/125000)⟩⟩, ⟨.polynomial 121, [41, 58, 94, 40, 31], ⟨357, true, (190519/1000000)⟩⟩, ⟨.polynomial 122, [42, 62, 33, 90, 16], ⟨279, true, (135097/500000)⟩⟩, ⟨.polynomial 118, [2, 60, 96, 59, 33], ⟨457, true, (169269/1000000)⟩⟩, ⟨.polynomial 144, [97, 46, 35, 61, 34], ⟨157, true, (56289/250000)⟩⟩]
def state120 : List Endpoint := [⟨157, true, (56289/250000)⟩, ⟨457, true, (169269/1000000)⟩, ⟨279, true, (135097/500000)⟩, ⟨357, true, (190519/1000000)⟩, ⟨247, true, (41833/125000)⟩, ⟨47, true, (291691/1000000)⟩, ⟨27, true, (301713/1000000)⟩, ⟨169, true, (63417/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 123, [98, 58, 2, 62, 35], ⟨579, true, (37939/250000)⟩⟩, ⟨.polynomial 145, [10, 103, 45, 29, 46, 13, 36], ⟨35, true, (344231/500000)⟩⟩, ⟨.polynomial 146, [99, 104, 49, 30, 38, 14, 37], ⟨15, true, (514381/1000000)⟩⟩, ⟨.polynomial 114, [99, 105, 94, 1, 58, 0, 22], ⟨45, true, (28009/50000)⟩⟩, ⟨.polynomial 114, [23, 92, 100, 106, 95, 2, 1], ⟨347, false, (285413/1000000)⟩⟩, ⟨.polynomial 13, [44, 105, 95, 62, 42, 106, 57], ⟨129, true, (43257/100000)⟩⟩, ⟨.polynomial 147, [42, 106, 71, 63, 8, 107, 86], ⟨67, true, (156063/1000000)⟩⟩, ⟨.polynomial 148, [103, 0, 98, 17, 62, 108, 26], ⟨46, true, (63491/200000)⟩⟩]
def state121 : List Endpoint := [⟨46, true, (63491/200000)⟩, ⟨67, true, (156063/1000000)⟩, ⟨129, true, (43257/100000)⟩, ⟨347, false, (285413/1000000)⟩, ⟨45, true, (28009/50000)⟩, ⟨15, true, (514381/1000000)⟩, ⟨35, true, (344231/500000)⟩, ⟨579, true, (37939/250000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨46, true, (63491/200000)⟩, ⟨129, true, (43257/100000)⟩, ⟨347, false, (285413/1000000)⟩, ⟨45, true, (28009/50000)⟩, ⟨15, true, (514381/1000000)⟩, ⟨579, true, (37939/250000)⟩, ⟨157, true, (56289/250000)⟩, ⟨457, true, (169269/1000000)⟩, ⟨279, true, (135097/500000)⟩, ⟨357, true, (190519/1000000)⟩, ⟨247, true, (41833/125000)⟩, ⟨47, true, (291691/1000000)⟩, ⟨27, true, (301713/1000000)⟩, ⟨169, true, (63417/500000)⟩, ⟨156, true, (217083/1000000)⟩, ⟨236, true, (1304/3125)⟩, ⟨36, true, (38953/125000)⟩, ⟨269, true, (114323/500000)⟩, ⟨149, true, (13447/40000)⟩, ⟨145, true, (230253/500000)⟩, ⟨146, false, (39571/200000)⟩, ⟨139, true, (226583/500000)⟩, ⟨137, false, (45639/125000)⟩, ⟨123, true, (613869/1000000)⟩, ⟨146, true, (162347/1000000)⟩, ⟨13, true, (31363/62500)⟩, ⟨245, true, (43589/125000)⟩, ⟨25, true, (231409/500000)⟩, ⟨358, true, (81483/500000)⟩, ⟨267, false, (319129/1000000)⟩, ⟨127, true, (490207/1000000)⟩, ⟨157, false, (65577/250000)⟩, ⟨125, true, (804181/1000000)⟩, ⟨167, true, (113079/1000000)⟩, ⟨17, true, (180391/500000)⟩, ⟨167, false, (30131/250000)⟩, ⟨127, false, (65651/125000)⟩, ⟨346, true, (335433/1000000)⟩, ⟨567, true, (62563/500000)⟩, ⟨256, true, (25487/50000)⟩, ⟨179, true, (2809/15625)⟩, ⟨78, false, (565933/1000000)⟩, ⟨135, false, (422571/500000)⟩, ⟨59, false, (262521/500000)⟩, ⟨15, false, (648651/1000000)⟩, ⟨234, true, (90549/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 30, 32, 34, 36, 37, 43, 44, 46, 47, 55, 57, 61, 62, 64, 70, 72, 73, 74, 75, 77, 78, 82, 85, 86, 87, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 149, [45, 34, 62, 12, 23, 11, 50], ⟨37, true, (430921/1000000)⟩⟩, ⟨.polynomial 150, [59, 0, 29, 12, 62, 68, 42], ⟨345, true, (170091/1000000)⟩⟩, ⟨.polynomial 151, [5, 25, 6, 47, 50, 49, 56], ⟨235, true, (197907/500000)⟩⟩, ⟨.polynomial 152, [9, 48, 60, 0, 10, 26, 51], ⟨237, true, (65031/200000)⟩⟩, ⟨.polynomial 153, [44, 1, 63, 36, 25, 68, 26], ⟨259, true, (12879/25000)⟩⟩, ⟨.polynomial 154, [29, 0, 18, 31, 23, 44, 54], ⟨469, true, (44563/125000)⟩⟩, ⟨.polynomial 155, [15, 23, 11, 21, 65, 45, 35], ⟨359, true, (241739/500000)⟩⟩, ⟨.polynomial 156, [62, 36, 23, 15, 72, 3, 19], ⟨369, false, (127121/250000)⟩⟩]
def state122 : List Endpoint := [⟨369, false, (127121/250000)⟩, ⟨359, true, (241739/500000)⟩, ⟨469, true, (44563/125000)⟩, ⟨259, true, (12879/25000)⟩, ⟨237, true, (65031/200000)⟩, ⟨235, true, (197907/500000)⟩, ⟨345, true, (170091/1000000)⟩, ⟨37, true, (430921/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 157, [8, 16, 2, 20, 73, 18, 37], ⟨49, true, (87919/125000)⟩⟩, ⟨.polynomial 158, [75, 17, 22, 21, 74, 39, 38], ⟨19, true, (170753/500000)⟩⟩, ⟨.polynomial 18, [16, 55, 40, 8, 74, 72, 59], ⟨347, true, (49219/250000)⟩⟩, ⟨.polynomial 159, [40, 53, 49, 34, 75, 71, 50], ⟨137, false, (180729/500000)⟩⟩, ⟨.polynomial 160, [30, 28, 2, 49, 3, 72, 4], ⟨14, true, (559947/1000000)⟩⟩, ⟨.polynomial 161, [0, 72, 31, 12, 3, 2, 66], ⟨137, true, (39343/125000)⟩⟩, ⟨.polynomial 115, [57, 2, 18, 73, 4, 23, 13], ⟨159, false, (178409/1000000)⟩⟩, ⟨.polynomial 162, [47, 74, 71, 11, 16, 24, 3], ⟨259, true, (518569/1000000)⟩⟩]
def state123 : List Endpoint := [⟨259, true, (518569/1000000)⟩, ⟨159, false, (178409/1000000)⟩, ⟨137, true, (39343/125000)⟩, ⟨14, true, (559947/1000000)⟩, ⟨137, false, (180729/500000)⟩, ⟨347, true, (49219/250000)⟩, ⟨19, true, (170753/500000)⟩, ⟨49, true, (87919/125000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def kept124 : List Endpoint := [⟨259, true, (518569/1000000)⟩, ⟨159, false, (178409/1000000)⟩, ⟨137, true, (39343/125000)⟩, ⟨137, false, (180729/500000)⟩, ⟨347, true, (49219/250000)⟩, ⟨369, false, (127121/250000)⟩, ⟨359, true, (241739/500000)⟩, ⟨235, true, (197907/500000)⟩, ⟨347, false, (285413/1000000)⟩, ⟨457, true, (169269/1000000)⟩, ⟨279, true, (135097/500000)⟩, ⟨169, true, (63417/500000)⟩, ⟨156, true, (217083/1000000)⟩, ⟨236, true, (1304/3125)⟩, ⟨149, true, (13447/40000)⟩, ⟨145, true, (230253/500000)⟩, ⟨146, false, (39571/200000)⟩, ⟨123, true, (613869/1000000)⟩, ⟨13, true, (31363/62500)⟩, ⟨25, true, (231409/500000)⟩, ⟨157, false, (65577/250000)⟩, ⟨125, true, (804181/1000000)⟩, ⟨167, true, (113079/1000000)⟩, ⟨167, false, (30131/250000)⟩, ⟨127, false, (65651/125000)⟩, ⟨567, true, (62563/500000)⟩, ⟨135, false, (422571/500000)⟩, ⟨15, false, (648651/1000000)⟩, ⟨234, true, (90549/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked124 : references state123 [0, 1, 2, 4, 5, 8, 9, 13, 18, 23, 24, 29, 30, 31, 34, 35, 36, 39, 41, 43, 47, 48, 49, 51, 52, 54, 58, 60, 61, 62, 63, 65, 67, 68, 72, 73, 75, 76, 79, 80, 81, 83] = some kept124 := by decide +kernel

def steps124 : List Step := [⟨.polynomial 163, [1, 8, 29, 3, 15, 36, 14], ⟨357, false, (145901/500000)⟩⟩, ⟨.polynomial 84, [8, 36, 22, 5, 18, 10, 27], ⟨247, true, (176919/500000)⟩⟩, ⟨.polynomial 164, [19, 43, 20, 41, 32, 22, 1], ⟨12, true, (4117/31250)⟩⟩, ⟨.polynomial 23, [40, 3, 41, 9, 16, 37, 36], ⟨569, true, (199999/1000000)⟩⟩, ⟨.polynomial 124, [32, 26, 8, 42, 2, 41, 20], ⟨237, true, (9059/25000)⟩⟩, ⟨.polynomial 125, [37, 28, 41, 43, 15, 42, 16], ⟨237, false, (224609/500000)⟩⟩, ⟨.polynomial 125, [1, 17, 42, 44, 16, 43, 29], ⟨239, true, (330791/500000)⟩⟩, ⟨.polynomial 25, [26, 18, 28, 47, 4, 3, 34], ⟨269, true, (15401/62500)⟩⟩]
def state124 : List Endpoint := [⟨269, true, (15401/62500)⟩, ⟨239, true, (330791/500000)⟩, ⟨237, false, (224609/500000)⟩, ⟨237, true, (9059/25000)⟩, ⟨569, true, (199999/1000000)⟩, ⟨12, true, (4117/31250)⟩, ⟨247, true, (176919/500000)⟩, ⟨357, false, (145901/500000)⟩] ++ kept124
theorem checked124 : replayWithCorners facts clauses kept124 steps124 = some state124 := by
  decide +kernel

def kept125 : List Endpoint := [⟨269, true, (15401/62500)⟩, ⟨239, true, (330791/500000)⟩, ⟨237, false, (224609/500000)⟩, ⟨237, true, (9059/25000)⟩, ⟨137, true, (39343/125000)⟩, ⟨369, false, (127121/250000)⟩, ⟨169, true, (63417/500000)⟩, ⟨156, true, (217083/1000000)⟩, ⟨123, true, (613869/1000000)⟩, ⟨127, false, (65651/125000)⟩, ⟨567, true, (62563/500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨379, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked125 : references state124 [0, 1, 2, 3, 10, 13, 19, 20, 25, 32, 33, 39, 44, 46, 47] = some kept125 := by decide +kernel

def steps125 : List Step := [⟨.polynomial 165, [9, 5, 4, 0, 3, 6, 8], ⟨679, false, (233833/1000000)⟩⟩, ⟨.polynomial 166, [3, 2, 13], ⟨279, true, (76341/250000)⟩⟩, ⟨.polynomial 34, [13, 15, 9], ⟨256, false, (529247/1000000)⟩⟩, ⟨.polynomial 167, [0, 17, 13], ⟨267, false, (311121/1000000)⟩⟩, ⟨.polynomial 168, [4, 2, 3], ⟨267, true, (317947/1000000)⟩⟩]
def state125 : List Endpoint := [⟨267, true, (317947/1000000)⟩, ⟨267, false, (311121/1000000)⟩, ⟨256, false, (529247/1000000)⟩, ⟨279, true, (76341/250000)⟩, ⟨679, false, (233833/1000000)⟩] ++ kept125
theorem checked125 : replayWithCorners facts clauses kept125 steps125 = some state125 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCQS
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hkept124 := retain_endpoints hstate123 retainChecked124
  have hstate124 := replayWithCorners_sound hs hx hr hkept124 checked124
  have hkept125 := retain_endpoints hstate124 retainChecked125
  have hstate125 := replayWithCorners_sound hs hx hr hkept125 checked125
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 1) (low := (317947/1000000)) (high := (311121/1000000))
    hstate125 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmmpmp
