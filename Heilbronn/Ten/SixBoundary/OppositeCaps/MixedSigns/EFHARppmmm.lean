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

/-! The scalar contradiction of the HA/EF route Rppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppmmm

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,0) false) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,5,6) true
    change 0 < sarea (W 0) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(1,[14, 479]), (-1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,4,6⟩
def clause : Clause := [[(-1,[25, 456]), (1,[45, 256]), (-1,[56, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(1,[46, 156]), (-1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (1,[256, 14]), (-1,[56, 124]), (-1,[26, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 6 0 4 5 9
def clause : Clause := [[(-1,[45, 169]), (-1,[459, 16]), (-1,[59, 146]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (-1,[257, 479]), (1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (-1,[249, 56]), (1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(1,[46, 167]), (-1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 7 2 4 1 6
def clause : Clause := [[(-1,[124, 67]), (-1,[146, 27]), (-1,[126, 47]), (1,[246, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(-1,[26, 146]), (-1,[46, 126]), (1,[16, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 39, 20], ⟨46, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [11, 39, 20], ⟨47, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [7, 31, 22], ⟨246, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [53, 45, 50, 49, 15], ⟨24, true, (42733/250000)⟩⟩, ⟨.polynomial 4, [54, 44, 51, 49, 16], ⟨25, true, (10349/50000)⟩⟩, ⟨.polynomial 5, [49, 44, 48, 46, 13], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [2, 26, 0, 38, 16], ⟨246, true, (189699/1000000)⟩⟩, ⟨.polynomial 7, [50, 24, 1, 26, 8], ⟨47, true, (923/6250)⟩⟩]
def state0 : List Endpoint := [⟨47, true, (923/6250)⟩, ⟨246, true, (189699/1000000)⟩, ⟨46, true, (68553/500000)⟩, ⟨25, true, (10349/50000)⟩, ⟨24, true, (42733/250000)⟩, ⟨246, false, (100899/200000)⟩, ⟨47, false, (380989/1000000)⟩, ⟨46, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 26, 50, 27, 18], ⟨479, true, (51977/500000)⟩⟩, ⟨.polynomial 9, [41, 26, 2, 28, 10], ⟨247, true, (78513/500000)⟩⟩, ⟨.polynomial 10, [5, 33, 51, 43, 21], ⟨256, true, (7581/62500)⟩⟩, ⟨.polynomial 11, [60, 31, 54, 40, 16], ⟨16, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [46, 27, 40, 38, 15], ⟨139, true, (10349/50000)⟩⟩, ⟨.polynomial 13, [45, 28, 41, 37, 16], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 14, [55, 34, 2, 37, 13], ⟨156, true, (71853/500000)⟩⟩, ⟨.polynomial 15, [44, 31, 42, 35, 12], ⟨169, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (102863/1000000)⟩, ⟨156, true, (71853/500000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨139, true, (10349/50000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨256, true, (7581/62500)⟩, ⟨247, true, (78513/500000)⟩, ⟨479, true, (51977/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 7, 51, 33, 14], ⟨679, true, (93479/1000000)⟩⟩, ⟨.polynomial 17, [37, 47, 34, 48, 36, 6, 23], ⟨167, true, (101547/1000000)⟩⟩, ⟨.polynomial 18, [62, 47, 41, 67, 59, 50, 21], ⟨46, true, (5549/40000)⟩⟩, ⟨.polynomial 19, [60, 6, 55, 45, 59, 44, 32], ⟨569, true, (35779/250000)⟩⟩, ⟨.polynomial 20, [15, 40, 61, 52, 68, 44, 30], ⟨256, true, (177659/1000000)⟩⟩, ⟨.polynomial 21, [17, 35, 63, 51, 68, 43, 25], ⟨57, true, (3793/31250)⟩⟩, ⟨.polynomial 22, [54, 36, 8, 52, 50, 44, 26], ⟨157, true, (57877/500000)⟩⟩, ⟨.polynomial 23, [19, 5, 55, 60, 72, 40, 33], ⟨267, true, (30063/250000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (30063/250000)⟩, ⟨157, true, (57877/500000)⟩, ⟨57, true, (3793/31250)⟩, ⟨256, true, (177659/1000000)⟩, ⟨569, true, (35779/250000)⟩, ⟨46, true, (5549/40000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨679, true, (93479/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [34, 5, 12], ⟨146, false, (20441/40000)⟩⟩, ⟨.polynomial 25, [35, 17, 44], ⟨17, false, (512309/1000000)⟩⟩, ⟨.polynomial 26, [67, 14, 11], ⟨15, true, (67989/200000)⟩⟩, ⟨.polynomial 27, [68, 63, 7], ⟨59, true, (82279/250000)⟩⟩, ⟨.polynomial 28, [16, 65, 10], ⟨17, true, (148893/500000)⟩⟩, ⟨.polynomial 29, [66, 65, 12], ⟨79, true, (279479/1000000)⟩⟩, ⟨.polynomial 30, [20, 60, 52], ⟨245, true, (171513/500000)⟩⟩, ⟨.polynomial 31, [10, 60, 16], ⟨125, true, (82873/200000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (82873/200000)⟩, ⟨245, true, (171513/500000)⟩, ⟨79, true, (279479/1000000)⟩, ⟨17, true, (148893/500000)⟩, ⟨59, true, (82279/250000)⟩, ⟨15, true, (67989/200000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨146, false, (20441/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [61, 8, 14], ⟨127, true, (314799/1000000)⟩⟩, ⟨.polynomial 33, [62, 60, 17], ⟨129, true, (288863/1000000)⟩⟩, ⟨.polynomial 34, [53, 51, 16], ⟨146, true, (287547/1000000)⟩⟩, ⟨.polynomial 35, [52, 26, 18], ⟨469, true, (290433/1000000)⟩⟩, ⟨.polynomial 36, [59, 11], ⟨145, true, (139629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, false⟩, [47, 2, 25, 18, 10, 0], ⟨156, true, (931/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [48, 3, 26, 19, 10, 59, 53], ⟨569, true, (91583/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [49, 58, 10, 31, 35, 71], ⟨247, true, (78611/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (78611/500000)⟩, ⟨569, true, (91583/500000)⟩, ⟨156, true, (931/6250)⟩, ⟨145, true, (139629/1000000)⟩, ⟨469, true, (290433/1000000)⟩, ⟨146, true, (287547/1000000)⟩, ⟨129, true, (288863/1000000)⟩, ⟨127, true, (314799/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (78611/500000)⟩, ⟨569, true, (91583/500000)⟩, ⟨156, true, (931/6250)⟩, ⟨145, true, (139629/1000000)⟩, ⟨469, true, (290433/1000000)⟩, ⟨146, true, (287547/1000000)⟩, ⟨129, true, (288863/1000000)⟩, ⟨127, true, (314799/1000000)⟩, ⟨125, true, (82873/200000)⟩, ⟨245, true, (171513/500000)⟩, ⟨79, true, (279479/1000000)⟩, ⟨17, true, (148893/500000)⟩, ⟨59, true, (82279/250000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨157, true, (57877/500000)⟩, ⟨57, true, (3793/31250)⟩, ⟨256, true, (177659/1000000)⟩, ⟨167, true, (101547/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨47, true, (923/6250)⟩, ⟨24, true, (42733/250000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 22, 26, 28, 32, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 59, 61, 62, 67, 69, 70, 72, 76, 77, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [31, 36, 11, 20, 46, 18], ⟨479, true, (108847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [32, 37, 12, 21, 13, 38, 35], ⟨579, true, (61081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [32, 1, 12, 22, 23, 52], ⟨27, true, (53003/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [32, 5, 22, 48, 24, 12, 45], ⟨246, true, (135779/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [33, 6, 23, 49, 1, 45, 11], ⟨267, true, (127189/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [33, 6, 48, 50, 36, 8, 23], ⟨146, false, (126121/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [19, 23, 50, 25, 53, 26], ⟨46, true, (77871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [34, 45, 48, 7, 58, 0, 52], ⟨67, true, (6341/62500)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (6341/62500)⟩, ⟨46, true, (77871/500000)⟩, ⟨146, false, (126121/250000)⟩, ⟨267, true, (127189/1000000)⟩, ⟨246, true, (135779/500000)⟩, ⟨27, true, (53003/500000)⟩, ⟨579, true, (61081/500000)⟩, ⟨479, true, (108847/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [35, 46, 49, 8, 47, 12, 9], ⟨679, true, (28031/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [35, 14, 49, 5, 61, 56], ⟨16, true, (52073/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [36, 15, 50, 6, 36], ⟨246, false, (123987/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [37, 16, 51, 7, 19, 14], ⟨156, true, (150753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [38, 17, 52, 8, 18, 30], ⟨169, true, (1341/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 0, 52, 53, 54, 27, 11], ⟨567, true, (25347/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [8, 31, 49, 50, 61, 7], ⟨47, true, (156647/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [37, 6, 14, 50, 36, 66, 65], ⟨27, true, (35693/250000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (35693/250000)⟩, ⟨47, true, (156647/1000000)⟩, ⟨567, true, (25347/250000)⟩, ⟨169, true, (1341/12500)⟩, ⟨156, true, (150753/1000000)⟩, ⟨246, false, (123987/250000)⟩, ⟨16, true, (52073/500000)⟩, ⟨679, true, (28031/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [8, 51], ⟨14, true, (350653/500000)⟩⟩, ⟨.polynomial 38, [9, 52], ⟨49, true, (350653/500000)⟩⟩, ⟨.polynomial 39, [13, 53], ⟨124, true, (727039/1000000)⟩⟩, ⟨.polynomial 40, [4, 34, 57], ⟨45, true, (371023/1000000)⟩⟩, ⟨.polynomial 0, [51, 13, 10], ⟨146, false, (493101/1000000)⟩⟩, ⟨.polynomial 1, [52, 6, 57], ⟨17, false, (251671/500000)⟩⟩, ⟨.polynomial 41, [67, 65, 23], ⟨59, true, (184583/500000)⟩⟩, ⟨.polynomial 42, [39, 63, 11], ⟨125, true, (105353/250000)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (105353/250000)⟩, ⟨59, true, (184583/500000)⟩, ⟨17, false, (251671/500000)⟩, ⟨146, false, (493101/1000000)⟩, ⟨45, true, (371023/1000000)⟩, ⟨124, true, (727039/1000000)⟩, ⟨49, true, (350653/500000)⟩, ⟨14, true, (350653/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [64, 63, 11], ⟨129, true, (1833/6250)⟩⟩, ⟨.polynomial 44, [63, 60, 11], ⟨456, true, (71847/250000)⟩⟩, ⟨.polynomial 45, [61, 25, 17], ⟨469, true, (171001/500000)⟩⟩, ⟨.polynomial 3, [80, 9, 77, 76, 60], ⟨24, true, (171741/1000000)⟩⟩, ⟨.polynomial 4, [81, 5, 78, 76, 61], ⟨25, true, (216971/1000000)⟩⟩, ⟨.polynomial 46, [12, 21, 14, 19, 7], ⟨46, true, (17377/100000)⟩⟩, ⟨.polynomial 7, [13, 65, 0, 66, 9], ⟨47, true, (165041/1000000)⟩⟩, ⟨.polynomial 8, [0, 49, 13, 67, 62], ⟨479, true, (112469/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (112469/1000000)⟩, ⟨47, true, (165041/1000000)⟩, ⟨46, true, (17377/100000)⟩, ⟨25, true, (216971/1000000)⟩, ⟨24, true, (171741/1000000)⟩, ⟨469, true, (171001/500000)⟩, ⟨456, true, (71847/250000)⟩, ⟨129, true, (1833/6250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (112469/1000000)⟩, ⟨47, true, (165041/1000000)⟩, ⟨46, true, (17377/100000)⟩, ⟨25, true, (216971/1000000)⟩, ⟨24, true, (171741/1000000)⟩, ⟨469, true, (171001/500000)⟩, ⟨456, true, (71847/250000)⟩, ⟨129, true, (1833/6250)⟩, ⟨125, true, (105353/250000)⟩, ⟨59, true, (184583/500000)⟩, ⟨146, false, (493101/1000000)⟩, ⟨45, true, (371023/1000000)⟩, ⟨124, true, (727039/1000000)⟩, ⟨49, true, (350653/500000)⟩, ⟨14, true, (350653/500000)⟩, ⟨27, true, (35693/250000)⟩, ⟨246, false, (123987/250000)⟩, ⟨679, true, (28031/200000)⟩, ⟨67, true, (6341/62500)⟩, ⟨246, true, (135779/500000)⟩, ⟨579, true, (61081/500000)⟩, ⟨145, true, (139629/1000000)⟩, ⟨146, true, (287547/1000000)⟩, ⟨256, true, (177659/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 21, 23, 24, 28, 30, 35, 37, 48, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 80, 81, 82, 83, 84, 85] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [12, 36, 19, 37, 10], ⟨247, true, (188337/1000000)⟩⟩, ⟨.polynomial 11, [50, 23, 15, 42, 29], ⟨16, true, (104921/1000000)⟩⟩, ⟨.polynomial 13, [14, 37, 9, 23, 28], ⟨149, true, (129347/1000000)⟩⟩, ⟨.polynomial 15, [44, 8, 43, 25, 19], ⟨169, true, (29513/250000)⟩⟩, ⟨.polynomial 17, [26, 46, 40, 12, 41, 27, 33], ⟨167, true, (239/2000)⟩⟩, ⟨.polynomial 20, [8, 27, 49, 17, 53, 26, 37], ⟨256, true, (23737/125000)⟩⟩, ⟨.polynomial 21, [10, 26, 19, 48, 53, 45, 33], ⟨57, true, (127951/1000000)⟩⟩, ⟨.polynomial 22, [19, 27, 4, 49, 14, 46, 34], ⟨157, true, (73087/500000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (73087/500000)⟩, ⟨57, true, (127951/1000000)⟩, ⟨256, true, (23737/125000)⟩, ⟨167, true, (239/2000)⟩, ⟨169, true, (29513/250000)⟩, ⟨149, true, (129347/1000000)⟩, ⟨16, true, (104921/1000000)⟩, ⟨247, true, (188337/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [19, 4, 46, 6, 17, 30, 39], ⟨156, true, (190283/1000000)⟩⟩, ⟨.polynomial 23, [13, 4, 21, 27, 58, 45, 41], ⟨267, true, (136701/1000000)⟩⟩, ⟨.polynomial 24, [42, 12, 8], ⟨146, false, (237149/500000)⟩⟩, ⟨.polynomial 25, [43, 12, 48], ⟨17, false, (123737/250000)⟩⟩, ⟨.polynomial 28, [10, 30, 7], ⟨17, true, (325877/1000000)⟩⟩, ⟨.polynomial 31, [7, 54, 4], ⟨125, true, (473179/1000000)⟩⟩, ⟨.polynomial 32, [55, 4, 9], ⟨127, true, (349201/1000000)⟩⟩, ⟨.polynomial 33, [56, 55, 11], ⟨129, true, (76013/250000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (76013/250000)⟩, ⟨127, true, (349201/1000000)⟩, ⟨125, true, (473179/1000000)⟩, ⟨17, true, (325877/1000000)⟩, ⟨17, false, (123737/250000)⟩, ⟨146, false, (237149/500000)⟩, ⟨267, true, (136701/1000000)⟩, ⟨156, true, (190283/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [53, 52, 11], ⟨146, true, (611/2000)⟩⟩, ⟨.polynomial 35, [53, 17, 34], ⟨469, true, (43203/125000)⟩⟩, ⟨.polynomial 36, [24, 7], ⟨145, true, (30829/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [51, 2, 17, 21, 28, 57, 54], ⟨569, true, (41009/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [52, 57, 7, 21, 69, 48], ⟨127, false, (564643/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [53, 58, 8, 22, 34, 18], ⟨479, true, (114967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 59, 9, 23, 31, 60, 57], ⟨579, true, (31777/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 14, 21, 67, 38, 65, 8], ⟨267, true, (143451/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (143451/1000000)⟩, ⟨579, true, (31777/250000)⟩, ⟨479, true, (114967/1000000)⟩, ⟨127, false, (564643/1000000)⟩, ⟨569, true, (41009/200000)⟩, ⟨145, true, (30829/200000)⟩, ⟨469, true, (43203/125000)⟩, ⟨146, true, (611/2000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [12, 19, 42, 22, 38, 25], ⟨46, true, (178741/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [13, 20, 43, 23, 29, 37, 24], ⟨246, true, (57817/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [55, 65, 68, 25, 74, 1, 70], ⟨67, true, (26139/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [56, 66, 69, 26, 67, 9, 7], ⟨679, true, (2463/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [56, 11, 69, 2, 77, 42], ⟨16, true, (53413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [57, 12, 70, 3, 57], ⟨246, false, (95599/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [58, 13, 71, 4, 14, 27], ⟨169, true, (1197/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [56, 0, 71, 72, 73, 23, 8], ⟨567, true, (53551/500000)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (53551/500000)⟩, ⟨169, true, (1197/10000)⟩, ⟨246, false, (95599/200000)⟩, ⟨16, true, (53413/500000)⟩, ⟨679, true, (2463/15625)⟩, ⟨67, true, (26139/250000)⟩, ⟨246, true, (57817/200000)⟩, ⟨46, true, (178741/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨567, true, (53551/500000)⟩, ⟨169, true, (1197/10000)⟩, ⟨246, false, (95599/200000)⟩, ⟨16, true, (53413/500000)⟩, ⟨679, true, (2463/15625)⟩, ⟨67, true, (26139/250000)⟩, ⟨246, true, (57817/200000)⟩, ⟨46, true, (178741/1000000)⟩, ⟨267, true, (143451/1000000)⟩, ⟨579, true, (31777/250000)⟩, ⟨479, true, (114967/1000000)⟩, ⟨127, false, (564643/1000000)⟩, ⟨569, true, (41009/200000)⟩, ⟨145, true, (30829/200000)⟩, ⟨146, true, (611/2000)⟩, ⟨125, true, (473179/1000000)⟩, ⟨146, false, (237149/500000)⟩, ⟨57, true, (127951/1000000)⟩, ⟨256, true, (23737/125000)⟩, ⟨167, true, (239/2000)⟩, ⟨149, true, (129347/1000000)⟩, ⟨24, true, (171741/1000000)⟩, ⟨14, true, (350653/500000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 25, 26, 27, 29, 36, 46, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [16, 19, 35, 36, 22, 7], ⟨47, true, (86279/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [24, 5, 11, 36, 22, 48, 47], ⟨27, true, (145399/1000000)⟩⟩, ⟨.polynomial 37, [7, 37], ⟨14, true, (352203/500000)⟩⟩, ⟨.polynomial 38, [8, 38], ⟨49, true, (352203/500000)⟩⟩, ⟨.polynomial 39, [12, 39], ⟨124, true, (743301/1000000)⟩⟩, ⟨.polynomial 40, [4, 22, 43], ⟨45, true, (393509/1000000)⟩⟩, ⟨.polynomial 0, [37, 13, 9], ⟨146, false, (233711/500000)⟩⟩, ⟨.polynomial 1, [38, 6, 43], ⟨17, false, (487431/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, false, (487431/1000000)⟩, ⟨146, false, (233711/500000)⟩, ⟨45, true, (393509/1000000)⟩, ⟨124, true, (743301/1000000)⟩, ⟨49, true, (352203/500000)⟩, ⟨14, true, (352203/500000)⟩, ⟨27, true, (145399/1000000)⟩, ⟨47, true, (86279/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [51, 50, 20], ⟨59, true, (78209/200000)⟩⟩, ⟨.polynomial 43, [49, 48, 10], ⟨129, true, (3057/10000)⟩⟩, ⟨.polynomial 44, [48, 45, 10], ⟨456, true, (146551/500000)⟩⟩, ⟨.polynomial 45, [46, 21, 15], ⟨469, true, (365599/1000000)⟩⟩, ⟨.polynomial 3, [61, 8, 58, 57, 45], ⟨24, true, (34417/200000)⟩⟩, ⟨.polynomial 4, [62, 4, 59, 57, 46], ⟨25, true, (43879/200000)⟩⟩, ⟨.polynomial 46, [11, 19, 13, 17, 6], ⟨46, true, (47229/250000)⟩⟩, ⟨.polynomial 7, [12, 50, 0, 51, 8], ⟨47, true, (88869/500000)⟩⟩]
def state14 : List Endpoint := [⟨47, true, (88869/500000)⟩, ⟨46, true, (47229/250000)⟩, ⟨25, true, (43879/200000)⟩, ⟨24, true, (34417/200000)⟩, ⟨469, true, (365599/1000000)⟩, ⟨456, true, (146551/500000)⟩, ⟨129, true, (3057/10000)⟩, ⟨59, true, (78209/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [0, 36, 12, 52, 47], ⟨479, true, (117531/1000000)⟩⟩, ⟨.polynomial 9, [12, 52, 23, 53, 10], ⟨247, true, (205407/1000000)⟩⟩, ⟨.polynomial 11, [66, 32, 15, 58, 45], ⟨16, true, (21431/200000)⟩⟩, ⟨.polynomial 13, [14, 53, 9, 32, 44], ⟨149, true, (69251/500000)⟩⟩, ⟨.polynomial 15, [60, 8, 59, 34, 22], ⟨169, true, (13057/100000)⟩⟩, ⟨.polynomial 17, [35, 62, 56, 36, 57, 39, 49], ⟨167, true, (130547/1000000)⟩⟩, ⟨.polynomial 20, [8, 36, 65, 17, 69, 35, 53], ⟨256, true, (199853/1000000)⟩⟩, ⟨.polynomial 21, [10, 32, 19, 64, 69, 61, 49], ⟨57, true, (129299/1000000)⟩⟩]
def state15 : List Endpoint := [⟨57, true, (129299/1000000)⟩, ⟨256, true, (199853/1000000)⟩, ⟨167, true, (130547/1000000)⟩, ⟨169, true, (13057/100000)⟩, ⟨149, true, (69251/500000)⟩, ⟨16, true, (21431/200000)⟩, ⟨247, true, (205407/1000000)⟩, ⟨479, true, (117531/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [19, 33, 4, 65, 14, 62, 50], ⟨157, true, (38731/250000)⟩⟩, ⟨.polynomial 47, [19, 4, 62, 6, 16, 39, 55], ⟨156, true, (107711/500000)⟩⟩, ⟨.polynomial 23, [13, 4, 21, 31, 74, 61, 57], ⟨267, true, (144531/1000000)⟩⟩, ⟨.polynomial 24, [58, 12, 8], ⟨146, false, (228459/500000)⟩⟩, ⟨.polynomial 25, [59, 12, 64], ⟨17, false, (482251/1000000)⟩⟩, ⟨.polynomial 48, [14, 59, 71], ⟨469, false, (278707/500000)⟩⟩, ⟨.polynomial 28, [11, 35, 8], ⟨17, true, (171129/500000)⟩⟩, ⟨.polynomial 31, [8, 71, 5], ⟨125, true, (20331/40000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (20331/40000)⟩, ⟨17, true, (171129/500000)⟩, ⟨469, false, (278707/500000)⟩, ⟨17, false, (482251/1000000)⟩, ⟨146, false, (228459/500000)⟩, ⟨267, true, (144531/1000000)⟩, ⟨156, true, (107711/500000)⟩, ⟨157, true, (38731/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [72, 5, 10], ⟨127, true, (184039/500000)⟩⟩, ⟨.polynomial 33, [73, 72, 12], ⟨129, true, (31657/100000)⟩⟩, ⟨.polynomial 34, [70, 69, 12], ⟨146, true, (316547/1000000)⟩⟩, ⟨.polynomial 35, [70, 18, 39], ⟨469, true, (368163/1000000)⟩⟩, ⟨.polynomial 49, [2, 47], ⟨179, true, (141839/1000000)⟩⟩, ⟨.polynomial 36, [26, 9], ⟨145, true, (162189/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [69, 3, 19, 23, 29, 75, 72], ⟨569, true, (109147/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [70, 75, 8, 23, 87, 66], ⟨127, false, (68733/125000)⟩⟩]
def state17 : List Endpoint := [⟨127, false, (68733/125000)⟩, ⟨569, true, (109147/500000)⟩, ⟨145, true, (162189/1000000)⟩, ⟨179, true, (141839/1000000)⟩, ⟨469, true, (368163/1000000)⟩, ⟨146, true, (316547/1000000)⟩, ⟨129, true, (31657/100000)⟩, ⟨127, true, (184039/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, false, (68733/125000)⟩, ⟨569, true, (109147/500000)⟩, ⟨145, true, (162189/1000000)⟩, ⟨179, true, (141839/1000000)⟩, ⟨469, true, (368163/1000000)⟩, ⟨146, true, (316547/1000000)⟩, ⟨129, true, (31657/100000)⟩, ⟨127, true, (184039/500000)⟩, ⟨125, true, (20331/40000)⟩, ⟨17, true, (171129/500000)⟩, ⟨469, false, (278707/500000)⟩, ⟨17, false, (482251/1000000)⟩, ⟨146, false, (228459/500000)⟩, ⟨156, true, (107711/500000)⟩, ⟨157, true, (38731/250000)⟩, ⟨57, true, (129299/1000000)⟩, ⟨256, true, (199853/1000000)⟩, ⟨167, true, (130547/1000000)⟩, ⟨169, true, (13057/100000)⟩, ⟨149, true, (69251/500000)⟩, ⟨16, true, (21431/200000)⟩, ⟨247, true, (205407/1000000)⟩, ⟨47, true, (88869/500000)⟩, ⟨24, true, (34417/200000)⟩, ⟨59, true, (78209/200000)⟩, ⟨124, true, (743301/1000000)⟩, ⟨49, true, (352203/500000)⟩, ⟨14, true, (352203/500000)⟩, ⟨27, true, (145399/1000000)⟩, ⟨67, true, (26139/250000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 31, 35, 36, 37, 38, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [37, 42, 9, 22, 26, 19], ⟨479, true, (29923/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 43, 10, 23, 25, 44, 41], ⟨579, true, (12981/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [37, 15, 22, 51, 30, 49, 9], ⟨267, true, (2326/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [14, 20, 32, 23, 30, 25], ⟨46, true, (192213/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [15, 21, 33, 24, 27, 29, 25], ⟨246, true, (303333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [39, 49, 52, 26, 58, 1, 54], ⟨67, true, (26593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [40, 50, 53, 27, 58, 32, 30], ⟨79, true, (92423/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 51, 54, 28, 52, 11, 8], ⟨679, true, (83693/500000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (83693/500000)⟩, ⟨79, true, (92423/250000)⟩, ⟨67, true, (26593/250000)⟩, ⟨246, true, (303333/1000000)⟩, ⟨46, true, (192213/1000000)⟩, ⟨267, true, (2326/15625)⟩, ⟨579, true, (12981/100000)⟩, ⟨479, true, (29923/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [41, 13, 54, 3, 62, 35], ⟨16, true, (108327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [42, 14, 55, 4, 42], ⟨246, false, (116737/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [40, 28, 55, 56, 57, 24, 8], ⟨567, true, (108953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [23, 28, 52, 53, 38, 7], ⟨47, true, (36499/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 4, 11, 53, 35, 65, 64], ⟨27, true, (147781/1000000)⟩⟩, ⟨.polynomial 37, [7, 54], ⟨14, true, (353111/500000)⟩⟩, ⟨.polynomial 38, [8, 55], ⟨49, true, (353111/500000)⟩⟩, ⟨.polynomial 39, [12, 56], ⟨124, true, (374357/500000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (374357/500000)⟩, ⟨49, true, (353111/500000)⟩, ⟨14, true, (353111/500000)⟩, ⟨27, true, (147781/1000000)⟩, ⟨47, true, (36499/200000)⟩, ⟨567, true, (108953/1000000)⟩, ⟨246, false, (116737/250000)⟩, ⟨16, true, (108327/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [4, 31, 60], ⟨45, true, (202397/500000)⟩⟩, ⟨.polynomial 0, [54, 13, 8], ⟨146, false, (452449/1000000)⟩⟩, ⟨.polynomial 1, [55, 6, 60], ⟨17, false, (238747/500000)⟩⟩, ⟨.polynomial 41, [68, 67, 20], ⟨59, true, (202147/500000)⟩⟩, ⟨.polynomial 44, [64, 61, 9], ⟨456, true, (294953/1000000)⟩⟩, ⟨.polynomial 45, [62, 20, 13], ⟨469, true, (190039/500000)⟩⟩, ⟨.polynomial 3, [77, 7, 74, 73, 61], ⟨24, true, (86143/500000)⟩⟩, ⟨.polynomial 4, [78, 3, 75, 73, 62], ⟨25, true, (220863/1000000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (220863/1000000)⟩, ⟨24, true, (86143/500000)⟩, ⟨469, true, (190039/500000)⟩, ⟨456, true, (294953/1000000)⟩, ⟨59, true, (202147/500000)⟩, ⟨17, false, (238747/500000)⟩, ⟨146, false, (452449/1000000)⟩, ⟨45, true, (202397/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [10, 18, 12, 15, 5], ⟨46, true, (198727/1000000)⟩⟩, ⟨.polynomial 7, [11, 66, 0, 67, 7], ⟨47, true, (18601/100000)⟩⟩, ⟨.polynomial 9, [10, 67, 21, 68, 8], ⟨247, true, (108123/500000)⟩⟩, ⟨.polynomial 50, [29, 68, 6, 69, 9], ⟨457, true, (23491/250000)⟩⟩, ⟨.polynomial 11, [82, 33, 14, 74, 61], ⟨16, true, (2713/25000)⟩⟩, ⟨.polynomial 13, [13, 69, 35, 31, 60], ⟨149, true, (36033/250000)⟩⟩, ⟨.polynomial 15, [76, 8, 75, 35, 20], ⟨169, true, (138743/1000000)⟩⟩, ⟨.polynomial 51, [5, 34, 24, 73, 12], ⟨479, true, (127257/1000000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (127257/1000000)⟩, ⟨169, true, (138743/1000000)⟩, ⟨149, true, (36033/250000)⟩, ⟨16, true, (2713/25000)⟩, ⟨457, true, (23491/250000)⟩, ⟨247, true, (108123/500000)⟩, ⟨47, true, (18601/100000)⟩, ⟨46, true, (198727/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (127257/1000000)⟩, ⟨169, true, (138743/1000000)⟩, ⟨149, true, (36033/250000)⟩, ⟨16, true, (2713/25000)⟩, ⟨457, true, (23491/250000)⟩, ⟨247, true, (108123/500000)⟩, ⟨47, true, (18601/100000)⟩, ⟨46, true, (198727/1000000)⟩, ⟨25, true, (220863/1000000)⟩, ⟨24, true, (86143/500000)⟩, ⟨59, true, (202147/500000)⟩, ⟨45, true, (202397/500000)⟩, ⟨124, true, (374357/500000)⟩, ⟨49, true, (353111/500000)⟩, ⟨14, true, (353111/500000)⟩, ⟨27, true, (147781/1000000)⟩, ⟨567, true, (108953/1000000)⟩, ⟨679, true, (83693/500000)⟩, ⟨67, true, (26593/250000)⟩, ⟨267, true, (2326/15625)⟩, ⟨579, true, (12981/100000)⟩, ⟨127, false, (68733/125000)⟩, ⟨145, true, (162189/1000000)⟩, ⟨146, true, (316547/1000000)⟩, ⟨129, true, (31657/100000)⟩, ⟨125, true, (20331/40000)⟩, ⟨256, true, (199853/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 21, 24, 26, 29, 30, 32, 34, 37, 38, 40, 48, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [23, 42, 37, 25, 38, 26, 30], ⟨167, true, (34527/250000)⟩⟩, ⟨.polynomial 52, [40, 16, 11, 6, 14, 43, 35], ⟨279, true, (24181/100000)⟩⟩, ⟨.polynomial 20, [10, 25, 46, 14, 49, 24, 35], ⟨256, true, (205351/1000000)⟩⟩, ⟨.polynomial 21, [12, 23, 16, 45, 49, 7, 31], ⟨57, true, (130359/1000000)⟩⟩, ⟨.polynomial 22, [16, 24, 6, 46, 28, 8, 32], ⟨157, true, (40029/250000)⟩⟩, ⟨.polynomial 47, [16, 6, 44, 8, 15, 28, 37], ⟨156, true, (115707/500000)⟩⟩, ⟨.polynomial 24, [39, 13, 9], ⟨146, false, (222871/500000)⟩⟩, ⟨.polynomial 25, [40, 13, 45], ⟨17, false, (473979/1000000)⟩⟩]
def state22 : List Endpoint := [⟨17, false, (473979/1000000)⟩, ⟨146, false, (222871/500000)⟩, ⟨156, true, (115707/500000)⟩, ⟨157, true, (40029/250000)⟩, ⟨57, true, (130359/1000000)⟩, ⟨256, true, (205351/1000000)⟩, ⟨279, true, (24181/100000)⟩, ⟨167, true, (34527/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [15, 40, 51], ⟨469, false, (547603/1000000)⟩⟩, ⟨.polynomial 28, [12, 27, 8], ⟨17, true, (353/1000)⟩⟩, ⟨.polynomial 31, [7, 51, 4], ⟨125, true, (105953/200000)⟩⟩, ⟨.polynomial 32, [52, 30, 10], ⟨127, true, (94993/250000)⟩⟩, ⟨.polynomial 33, [53, 52, 13], ⟨129, true, (324743/1000000)⟩⟩, ⟨.polynomial 53, [17, 50, 29], ⟨456, true, (295917/1000000)⟩⟩, ⟨.polynomial 34, [52, 51, 13], ⟨146, true, (81027/250000)⟩⟩, ⟨.polynomial 35, [52, 15, 32], ⟨469, true, (387643/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (387643/1000000)⟩, ⟨146, true, (81027/250000)⟩, ⟨456, true, (295917/1000000)⟩, ⟨129, true, (324743/1000000)⟩, ⟨127, true, (94993/250000)⟩, ⟨125, true, (105953/200000)⟩, ⟨17, true, (353/1000)⟩, ⟨469, false, (547603/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [3, 37], ⟨179, true, (150193/1000000)⟩⟩, ⟨.polynomial 36, [3, 10], ⟨145, true, (166979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [51, 3, 21, 25, 28, 57, 54], ⟨569, true, (22699/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [52, 57, 9, 25, 67, 48], ⟨127, false, (108047/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 58, 10, 26, 30, 59, 56], ⟨579, true, (131447/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 15, 24, 65, 36, 63, 9], ⟨267, true, (30529/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [14, 21, 40, 25, 36, 28], ⟨46, true, (5027/25000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [15, 22, 41, 26, 32, 35, 28], ⟨246, true, (155857/500000)⟩⟩]
def state24 : List Endpoint := [⟨246, true, (155857/500000)⟩, ⟨46, true, (5027/25000)⟩, ⟨267, true, (30529/200000)⟩, ⟨579, true, (131447/1000000)⟩, ⟨127, false, (108047/200000)⟩, ⟨569, true, (22699/100000)⟩, ⟨145, true, (166979/1000000)⟩, ⟨179, true, (150193/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [54, 28, 66, 29, 71, 1, 68], ⟨67, true, (107567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [55, 29, 67, 30, 71, 38, 35], ⟨79, true, (375849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [56, 30, 68, 31, 66, 10, 7], ⟨679, true, (34941/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [56, 12, 68, 3, 75, 41], ⟨16, true, (54661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [57, 13, 69, 4, 57], ⟨246, false, (459387/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [56, 30, 69, 70, 71, 24, 8], ⟨567, true, (13757/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [23, 29, 67, 68, 44, 7], ⟨47, true, (1893/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [24, 30, 68, 69, 43, 7], ⟨247, true, (3457/15625)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (3457/15625)⟩, ⟨47, true, (1893/10000)⟩, ⟨567, true, (13757/125000)⟩, ⟨246, false, (459387/1000000)⟩, ⟨16, true, (54661/500000)⟩, ⟨679, true, (34941/200000)⟩, ⟨79, true, (375849/1000000)⟩, ⟨67, true, (107567/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨247, true, (3457/15625)⟩, ⟨47, true, (1893/10000)⟩, ⟨567, true, (13757/125000)⟩, ⟨246, false, (459387/1000000)⟩, ⟨16, true, (54661/500000)⟩, ⟨679, true, (34941/200000)⟩, ⟨79, true, (375849/1000000)⟩, ⟨67, true, (107567/1000000)⟩, ⟨246, true, (155857/500000)⟩, ⟨46, true, (5027/25000)⟩, ⟨267, true, (30529/200000)⟩, ⟨579, true, (131447/1000000)⟩, ⟨127, false, (108047/200000)⟩, ⟨569, true, (22699/100000)⟩, ⟨145, true, (166979/1000000)⟩, ⟨179, true, (150193/1000000)⟩, ⟨146, true, (81027/250000)⟩, ⟨456, true, (295917/1000000)⟩, ⟨129, true, (324743/1000000)⟩, ⟨125, true, (105953/200000)⟩, ⟨469, false, (547603/1000000)⟩, ⟨146, false, (222871/500000)⟩, ⟨57, true, (130359/1000000)⟩, ⟨256, true, (205351/1000000)⟩, ⟨279, true, (24181/100000)⟩, ⟨167, true, (34527/250000)⟩, ⟨479, true, (127257/1000000)⟩, ⟨24, true, (86143/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 28, 29, 30, 31, 32, 41, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [21, 25, 36, 37, 28, 18, 39], ⟨279, false, (423591/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [22, 26, 37, 38, 15, 18], ⟨457, true, (96579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 7, 28, 38, 29, 48, 47], ⟨27, true, (149883/1000000)⟩⟩, ⟨.polynomial 37, [10, 39], ⟨14, true, (707417/1000000)⟩⟩, ⟨.polynomial 38, [11, 40], ⟨49, true, (707417/1000000)⟩⟩, ⟨.polynomial 39, [15, 41], ⟨124, true, (150499/200000)⟩⟩, ⟨.polynomial 40, [7, 28, 4], ⟨45, true, (208119/500000)⟩⟩, ⟨.polynomial 0, [40, 16, 11], ⟨146, false, (442587/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (442587/1000000)⟩, ⟨45, true, (208119/500000)⟩, ⟨124, true, (150499/200000)⟩, ⟨49, true, (707417/1000000)⟩, ⟨14, true, (707417/1000000)⟩, ⟨27, true, (149883/1000000)⟩, ⟨457, true, (96579/1000000)⟩, ⟨279, false, (423591/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [41, 9, 45], ⟨17, false, (470689/1000000)⟩⟩, ⟨.polynomial 41, [52, 51, 22], ⟨59, true, (41299/100000)⟩⟩, ⟨.polynomial 54, [10, 34, 36], ⟨249, true, (118063/200000)⟩⟩, ⟨.polynomial 44, [9, 47, 13], ⟨456, true, (59927/200000)⟩⟩, ⟨.polynomial 45, [48, 38, 17], ⟨469, true, (197481/500000)⟩⟩, ⟨.polynomial 3, [61, 8, 58, 57, 47], ⟨24, true, (86209/500000)⟩⟩, ⟨.polynomial 46, [10, 21, 15, 18, 5], ⟨46, true, (205633/1000000)⟩⟩, ⟨.polynomial 7, [11, 51, 0, 52, 7], ⟨47, true, (191857/1000000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (191857/1000000)⟩, ⟨46, true, (205633/1000000)⟩, ⟨24, true, (86209/500000)⟩, ⟨469, true, (197481/500000)⟩, ⟨456, true, (59927/200000)⟩, ⟨249, true, (118063/200000)⟩, ⟨59, true, (41299/100000)⟩, ⟨17, false, (470689/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [10, 52, 24, 53, 8], ⟨247, true, (11181/50000)⟩⟩, ⟨.polynomial 11, [64, 33, 13, 57, 46], ⟨16, true, (109449/1000000)⟩⟩, ⟨.polynomial 15, [58, 5, 57, 34, 21], ⟨169, true, (145571/1000000)⟩⟩, ⟨.polynomial 51, [3, 34, 25, 56, 10], ⟨479, true, (135481/1000000)⟩⟩, ⟨.polynomial 55, [3, 31, 61, 0, 19], ⟨457, true, (99137/1000000)⟩⟩, ⟨.polynomial 17, [37, 62, 57, 40, 58, 44, 51], ⟨167, true, (35691/250000)⟩⟩, ⟨.polynomial 56, [8, 35, 11, 65, 67, 10, 54], ⟨256, true, (105819/500000)⟩⟩, ⟨.polynomial 21, [9, 34, 18, 64, 68, 2, 51], ⟨57, true, (66237/500000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (66237/500000)⟩, ⟨256, true, (105819/500000)⟩, ⟨167, true, (35691/250000)⟩, ⟨457, true, (99137/1000000)⟩, ⟨479, true, (135481/1000000)⟩, ⟨169, true, (145571/1000000)⟩, ⟨16, true, (109449/1000000)⟩, ⟨247, true, (11181/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [17, 5, 62, 6, 14, 40, 56], ⟨156, true, (121897/500000)⟩⟩, ⟨.polynomial 24, [58, 10, 7], ⟨146, false, (437907/1000000)⟩⟩, ⟨.polynomial 25, [59, 10, 63], ⟨17, false, (117033/250000)⟩⟩, ⟨.polynomial 48, [12, 59, 69], ⟨469, false, (540697/1000000)⟩⟩, ⟨.polynomial 28, [10, 35, 6], ⟨17, true, (17989/50000)⟩⟩, ⟨.polynomial 31, [6, 69, 4], ⟨125, true, (34277/62500)⟩⟩, ⟨.polynomial 32, [70, 40, 8], ⟨127, true, (388409/1000000)⟩⟩, ⟨.polynomial 33, [71, 70, 12], ⟨129, true, (331571/1000000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (331571/1000000)⟩, ⟨127, true, (388409/1000000)⟩, ⟨125, true, (34277/62500)⟩, ⟨17, true, (17989/50000)⟩, ⟨469, false, (540697/1000000)⟩, ⟨17, false, (117033/250000)⟩, ⟨146, false, (437907/1000000)⟩, ⟨156, true, (121897/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨129, true, (331571/1000000)⟩, ⟨127, true, (388409/1000000)⟩, ⟨125, true, (34277/62500)⟩, ⟨17, true, (17989/50000)⟩, ⟨469, false, (540697/1000000)⟩, ⟨17, false, (117033/250000)⟩, ⟨146, false, (437907/1000000)⟩, ⟨156, true, (121897/500000)⟩, ⟨57, true, (66237/500000)⟩, ⟨256, true, (105819/500000)⟩, ⟨167, true, (35691/250000)⟩, ⟨457, true, (99137/1000000)⟩, ⟨479, true, (135481/1000000)⟩, ⟨169, true, (145571/1000000)⟩, ⟨16, true, (109449/1000000)⟩, ⟨247, true, (11181/50000)⟩, ⟨47, true, (191857/1000000)⟩, ⟨46, true, (205633/1000000)⟩, ⟨24, true, (86209/500000)⟩, ⟨59, true, (41299/100000)⟩, ⟨124, true, (150499/200000)⟩, ⟨49, true, (707417/1000000)⟩, ⟨14, true, (707417/1000000)⟩, ⟨27, true, (149883/1000000)⟩, ⟨567, true, (13757/125000)⟩, ⟨679, true, (34941/200000)⟩, ⟨67, true, (107567/1000000)⟩, ⟨127, false, (108047/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 29, 34, 37, 39, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [11, 36, 24], ⟨456, true, (302193/1000000)⟩⟩, ⟨.polynomial 34, [38, 37, 11], ⟨146, true, (82191/250000)⟩⟩, ⟨.polynomial 35, [38, 14, 27], ⟨469, true, (201593/500000)⟩⟩, ⟨.polynomial 49, [3, 30], ⟨179, true, (19559/125000)⟩⟩, ⟨.polynomial 36, [3, 10], ⟨145, true, (34567/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [38, 3, 19, 22, 24, 43, 40], ⟨569, true, (232711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [39, 43, 9, 22, 53, 35], ⟨127, false, (533429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [40, 44, 10, 23, 26, 45, 42], ⟨579, true, (132521/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (132521/1000000)⟩, ⟨127, false, (533429/1000000)⟩, ⟨569, true, (232711/1000000)⟩, ⟨145, true, (34567/200000)⟩, ⟨179, true, (19559/125000)⟩, ⟨469, true, (201593/500000)⟩, ⟨146, true, (82191/250000)⟩, ⟨456, true, (302193/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [39, 15, 22, 51, 31, 49, 9], ⟨267, true, (77819/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [14, 19, 35, 23, 31, 25], ⟨46, true, (41481/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [15, 20, 36, 24, 28, 30, 25], ⟨246, true, (158839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [41, 22, 52, 26, 57, 1, 54], ⟨67, true, (108419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [42, 23, 53, 27, 57, 33, 31], ⟨79, true, (380167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [43, 24, 54, 28, 52, 10, 7], ⟨679, true, (90043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [43, 12, 54, 3, 61, 36], ⟨16, true, (109943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [44, 13, 55, 4, 44], ⟨246, false, (454731/1000000)⟩⟩]
def state31 : List Endpoint := [⟨246, false, (454731/1000000)⟩, ⟨16, true, (109943/1000000)⟩, ⟨679, true, (90043/500000)⟩, ⟨79, true, (380167/1000000)⟩, ⟨67, true, (108419/1000000)⟩, ⟨246, true, (158839/500000)⟩, ⟨46, true, (41481/200000)⟩, ⟨267, true, (77819/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [22, 26, 52, 53, 38, 6], ⟨47, true, (48571/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [23, 27, 53, 54, 45, 17, 56], ⟨279, false, (207019/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [24, 28, 54, 55, 13, 17], ⟨457, true, (100883/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [23, 5, 31, 55, 37, 65, 64], ⟨27, true, (151443/1000000)⟩⟩, ⟨.polynomial 37, [8, 56], ⟨14, true, (708269/1000000)⟩⟩, ⟨.polynomial 39, [12, 57], ⟨124, true, (23609/31250)⟩⟩, ⟨.polynomial 40, [5, 30, 3], ⟨45, true, (427641/1000000)⟩⟩, ⟨.polynomial 0, [56, 13, 8], ⟨146, false, (435641/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, false, (435641/1000000)⟩, ⟨45, true, (427641/1000000)⟩, ⟨124, true, (23609/31250)⟩, ⟨14, true, (708269/1000000)⟩, ⟨27, true, (151443/1000000)⟩, ⟨457, true, (100883/1000000)⟩, ⟨279, false, (207019/500000)⟩, ⟨47, true, (48571/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 1, [57, 7, 61], ⟨17, false, (93141/200000)⟩⟩, ⟨.polynomial 57, [57, 15, 67], ⟨469, false, (21557/40000)⟩⟩, ⟨.polynomial 58, [9, 13, 38], ⟨49, true, (177483/250000)⟩⟩, ⟨.polynomial 41, [70, 69, 21], ⟨59, true, (418711/1000000)⟩⟩, ⟨.polynomial 59, [16, 70, 14], ⟨79, true, (76301/200000)⟩⟩, ⟨.polynomial 45, [65, 41, 15], ⟨469, true, (408567/1000000)⟩⟩, ⟨.polynomial 3, [78, 3, 75, 74, 64], ⟨24, true, (172697/1000000)⟩⟩, ⟨.polynomial 46, [10, 19, 14, 16, 6], ⟨46, true, (42151/200000)⟩⟩]
def state33 : List Endpoint := [⟨46, true, (42151/200000)⟩, ⟨24, true, (172697/1000000)⟩, ⟨469, true, (408567/1000000)⟩, ⟨79, true, (76301/200000)⟩, ⟨59, true, (418711/1000000)⟩, ⟨49, true, (177483/250000)⟩, ⟨469, false, (21557/40000)⟩, ⟨17, false, (93141/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨46, true, (42151/200000)⟩, ⟨24, true, (172697/1000000)⟩, ⟨469, true, (408567/1000000)⟩, ⟨79, true, (76301/200000)⟩, ⟨59, true, (418711/1000000)⟩, ⟨469, false, (21557/40000)⟩, ⟨17, false, (93141/200000)⟩, ⟨146, false, (435641/1000000)⟩, ⟨45, true, (427641/1000000)⟩, ⟨124, true, (23609/31250)⟩, ⟨14, true, (708269/1000000)⟩, ⟨27, true, (151443/1000000)⟩, ⟨279, false, (207019/500000)⟩, ⟨246, false, (454731/1000000)⟩, ⟨679, true, (90043/500000)⟩, ⟨67, true, (108419/1000000)⟩, ⟨246, true, (158839/500000)⟩, ⟨267, true, (77819/500000)⟩, ⟨579, true, (132521/1000000)⟩, ⟨127, false, (533429/1000000)⟩, ⟨179, true, (19559/125000)⟩, ⟨146, true, (82191/250000)⟩, ⟨125, true, (34277/62500)⟩, ⟨256, true, (105819/500000)⟩, ⟨169, true, (145571/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 21, 23, 24, 25, 28, 30, 34, 41, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 7, [10, 33, 0, 34, 7], ⟨47, true, (196191/1000000)⟩⟩, ⟨.polynomial 9, [10, 34, 17, 35, 8], ⟨247, true, (229097/1000000)⟩⟩, ⟨.polynomial 60, [2, 26, 41, 23, 7], ⟨16, true, (113661/1000000)⟩⟩, ⟨.polynomial 15, [40, 5, 39, 24, 16], ⟨169, true, (37699/250000)⟩⟩, ⟨.polynomial 51, [3, 24, 7, 38, 10], ⟨479, true, (142103/1000000)⟩⟩, ⟨.polynomial 55, [3, 23, 43, 0, 17], ⟨457, true, (21049/200000)⟩⟩, ⟨.polynomial 17, [27, 44, 39, 28, 40, 29, 33], ⟨167, true, (29351/200000)⟩⟩, ⟨.polynomial 47, [15, 3, 42, 4, 11, 28, 36], ⟨156, true, (253433/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (253433/1000000)⟩, ⟨167, true, (29351/200000)⟩, ⟨457, true, (21049/200000)⟩, ⟨479, true, (142103/1000000)⟩, ⟨169, true, (37699/250000)⟩, ⟨16, true, (113661/1000000)⟩, ⟨247, true, (229097/1000000)⟩, ⟨47, true, (196191/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [38, 8, 5], ⟨146, false, (428573/1000000)⟩⟩, ⟨.polynomial 25, [39, 8, 43], ⟨17, false, (231899/500000)⟩⟩, ⟨.polynomial 48, [10, 39, 49], ⟨469, false, (21423/40000)⟩⟩, ⟨.polynomial 61, [10, 14, 6], ⟨49, true, (719799/1000000)⟩⟩, ⟨.polynomial 28, [9, 27, 5], ⟨17, true, (73767/200000)⟩⟩, ⟨.polynomial 32, [50, 30, 6], ⟨127, true, (395393/1000000)⟩⟩, ⟨.polynomial 33, [51, 50, 10], ⟨129, true, (84199/250000)⟩⟩, ⟨.polynomial 34, [49, 48, 8], ⟨146, true, (66551/200000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (66551/200000)⟩, ⟨129, true, (84199/250000)⟩, ⟨127, true, (395393/1000000)⟩, ⟨17, true, (73767/200000)⟩, ⟨49, true, (719799/1000000)⟩, ⟨469, false, (21423/40000)⟩, ⟨17, false, (231899/500000)⟩, ⟨146, false, (428573/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [49, 11, 30], ⟨469, true, (415189/1000000)⟩⟩, ⟨.polynomial 49, [2, 36], ⟨179, true, (80589/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [48, 2, 15, 18, 48], ⟨46, false, (306573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [49, 3, 16, 19, 23, 54, 51], ⟨569, true, (47387/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [50, 54, 7, 19, 64, 46], ⟨127, false, (8256/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 55, 8, 20, 25, 56, 53], ⟨579, true, (133227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 14, 19, 62, 33, 60, 8], ⟨267, true, (39513/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [13, 16, 38, 20, 33, 22], ⟨46, true, (213647/1000000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (213647/1000000)⟩, ⟨267, true, (39513/250000)⟩, ⟨579, true, (133227/1000000)⟩, ⟨127, false, (8256/15625)⟩, ⟨569, true, (47387/200000)⟩, ⟨46, false, (306573/1000000)⟩, ⟨179, true, (80589/500000)⟩, ⟨469, true, (415189/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [14, 17, 39, 21, 25, 33, 22], ⟨246, true, (322753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [52, 19, 63, 23, 68, 1, 65], ⟨67, true, (109261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [53, 20, 64, 24, 68, 14, 30], ⟨79, true, (384799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 21, 65, 25, 63, 10, 7], ⟨679, true, (36843/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [54, 12, 65, 3, 54], ⟨246, false, (22537/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [20, 22, 62, 63, 39, 5], ⟨47, true, (40011/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [21, 23, 63, 64, 55, 15, 66], ⟨279, false, (25177/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [20, 3, 26, 64, 32, 74, 73], ⟨27, true, (15271/100000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (15271/100000)⟩, ⟨279, false, (25177/62500)⟩, ⟨47, true, (40011/200000)⟩, ⟨246, false, (22537/50000)⟩, ⟨679, true, (36843/200000)⟩, ⟨79, true, (384799/1000000)⟩, ⟨67, true, (109261/1000000)⟩, ⟨246, true, (322753/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨27, true, (15271/100000)⟩, ⟨279, false, (25177/62500)⟩, ⟨47, true, (40011/200000)⟩, ⟨246, false, (22537/50000)⟩, ⟨679, true, (36843/200000)⟩, ⟨79, true, (384799/1000000)⟩, ⟨67, true, (109261/1000000)⟩, ⟨246, true, (322753/1000000)⟩, ⟨46, true, (213647/1000000)⟩, ⟨267, true, (39513/250000)⟩, ⟨579, true, (133227/1000000)⟩, ⟨127, false, (8256/15625)⟩, ⟨569, true, (47387/200000)⟩, ⟨46, false, (306573/1000000)⟩, ⟨179, true, (80589/500000)⟩, ⟨146, true, (66551/200000)⟩, ⟨479, true, (142103/1000000)⟩, ⟨169, true, (37699/250000)⟩, ⟨16, true, (113661/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 27, 28, 29, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [6, 26], ⟨14, true, (709111/1000000)⟩⟩, ⟨.polynomial 39, [10, 27], ⟨124, true, (378951/500000)⟩⟩, ⟨.polynomial 0, [25, 10, 20], ⟨146, false, (425681/1000000)⟩⟩, ⟨.polynomial 1, [26, 5, 30], ⟨17, false, (229967/500000)⟩⟩, ⟨.polynomial 57, [26, 12, 36], ⟨469, false, (532683/1000000)⟩⟩, ⟨.polynomial 58, [7, 10, 21], ⟨49, true, (726957/1000000)⟩⟩, ⟨.polynomial 41, [39, 38, 18], ⟨59, true, (84587/200000)⟩⟩, ⟨.polynomial 59, [13, 39, 11], ⟨79, true, (96619/250000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (96619/250000)⟩, ⟨59, true, (84587/200000)⟩, ⟨49, true, (726957/1000000)⟩, ⟨469, false, (532683/1000000)⟩, ⟨17, false, (229967/500000)⟩, ⟨146, false, (425681/1000000)⟩, ⟨124, true, (378951/500000)⟩, ⟨14, true, (709111/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [34, 24, 12], ⟨469, true, (209659/500000)⟩⟩, ⟨.polynomial 3, [45, 3, 44, 43, 33], ⟨24, true, (174583/1000000)⟩⟩, ⟨.polynomial 46, [9, 16, 12, 28, 6], ⟨46, true, (217893/1000000)⟩⟩, ⟨.polynomial 7, [10, 37, 0, 38, 8], ⟨47, true, (8101/40000)⟩⟩, ⟨.polynomial 9, [10, 38, 19, 39, 9], ⟨247, true, (118047/500000)⟩⟩, ⟨.polynomial 62, [2, 42, 45, 20, 8], ⟨26, true, (9439/100000)⟩⟩, ⟨.polynomial 63, [32, 40, 20, 29, 27], ⟨167, true, (153071/1000000)⟩⟩, ⟨.polynomial 60, [4, 32, 47, 30, 10], ⟨16, true, (119777/1000000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (119777/1000000)⟩, ⟨167, true, (153071/1000000)⟩, ⟨26, true, (9439/100000)⟩, ⟨247, true, (118047/500000)⟩, ⟨47, true, (8101/40000)⟩, ⟨46, true, (217893/1000000)⟩, ⟨24, true, (174583/1000000)⟩, ⟨469, true, (209659/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [46, 7, 45, 31, 19], ⟨169, true, (155173/1000000)⟩⟩, ⟨.polynomial 51, [5, 31, 9, 44, 13], ⟨479, true, (74559/500000)⟩⟩, ⟨.polynomial 55, [5, 28, 49, 0, 19], ⟨457, true, (28127/250000)⟩⟩, ⟨.polynomial 64, [17, 25, 34, 19, 49, 7, 15], ⟨246, true, (8287/25000)⟩⟩, ⟨.polynomial 65, [6, 52, 49], ⟨29, true, (28039/100000)⟩⟩, ⟨.polynomial 24, [44, 10, 5], ⟨146, false, (415319/1000000)⟩⟩, ⟨.polynomial 25, [45, 10, 49], ⟨17, false, (57183/125000)⟩⟩, ⟨.polynomial 48, [12, 45, 55], ⟨469, false, (528437/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, false, (528437/1000000)⟩, ⟨17, false, (57183/125000)⟩, ⟨146, false, (415319/1000000)⟩, ⟨29, true, (28039/100000)⟩, ⟨246, true, (8287/25000)⟩, ⟨457, true, (28127/250000)⟩, ⟨479, true, (74559/500000)⟩, ⟨169, true, (155173/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 28, [8, 30, 9], ⟨17, true, (382109/1000000)⟩⟩, ⟨.polynomial 33, [55, 54, 8], ⟨129, true, (341173/1000000)⟩⟩, ⟨.polynomial 34, [53, 52, 11], ⟨146, true, (339071/1000000)⟩⟩, ⟨.polynomial 35, [53, 9, 31], ⟨469, true, (426333/1000000)⟩⟩, ⟨.polynomial 49, [2, 39], ⟨179, true, (32991/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [52, 2, 13, 18, 52], ⟨46, false, (294141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [53, 3, 14, 19, 23, 58, 55], ⟨569, true, (241569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 58, 6, 19, 24, 59, 56], ⟨579, true, (133749/1000000)⟩⟩]
def state41 : List Endpoint := [⟨579, true, (133749/1000000)⟩, ⟨569, true, (241569/1000000)⟩, ⟨46, false, (294141/1000000)⟩, ⟨179, true, (32991/200000)⟩, ⟨469, true, (426333/1000000)⟩, ⟨146, true, (339071/1000000)⟩, ⟨129, true, (341173/1000000)⟩, ⟨17, true, (382109/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨579, true, (133749/1000000)⟩, ⟨569, true, (241569/1000000)⟩, ⟨46, false, (294141/1000000)⟩, ⟨179, true, (32991/200000)⟩, ⟨469, true, (426333/1000000)⟩, ⟨146, true, (339071/1000000)⟩, ⟨129, true, (341173/1000000)⟩, ⟨469, false, (528437/1000000)⟩, ⟨17, false, (57183/125000)⟩, ⟨146, false, (415319/1000000)⟩, ⟨29, true, (28039/100000)⟩, ⟨246, true, (8287/25000)⟩, ⟨457, true, (28127/250000)⟩, ⟨479, true, (74559/500000)⟩, ⟨169, true, (155173/1000000)⟩, ⟨16, true, (119777/1000000)⟩, ⟨167, true, (153071/1000000)⟩, ⟨26, true, (9439/100000)⟩, ⟨247, true, (118047/500000)⟩, ⟨47, true, (8101/40000)⟩, ⟨24, true, (174583/1000000)⟩, ⟨14, true, (709111/1000000)⟩, ⟨67, true, (109261/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 31, 38, 51, 52, 53, 54, 55, 58, 59, 61, 62, 63, 64, 65] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [8, 16, 22, 15, 21, 19], ⟨46, true, (222391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [26, 13, 33, 19, 18, 0, 35], ⟨67, true, (55333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [27, 14, 34, 20, 32, 6, 3], ⟨679, true, (94381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [27, 8, 34, 14, 27], ⟨246, false, (55553/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [13, 20, 32, 33, 25, 3], ⟨47, true, (41717/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [14, 21, 33, 34, 28, 11, 35], ⟨279, false, (24171/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [13, 3, 19, 34, 26, 23, 16], ⟨27, true, (155769/1000000)⟩⟩, ⟨.polynomial 37, [5, 35], ⟨14, true, (177629/250000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (177629/250000)⟩, ⟨27, true, (155769/1000000)⟩, ⟨279, false, (24171/62500)⟩, ⟨47, true, (41717/200000)⟩, ⟨246, false, (55553/125000)⟩, ⟨679, true, (94381/500000)⟩, ⟨67, true, (55333/500000)⟩, ⟨46, true, (222391/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [35, 7, 23], ⟨146, false, (410821/1000000)⟩⟩, ⟨.polynomial 1, [36, 4, 38], ⟨17, false, (112851/250000)⟩⟩, ⟨.polynomial 57, [36, 9, 43], ⟨469, false, (523939/1000000)⟩⟩, ⟨.polynomial 58, [37, 6, 24], ⟨79, false, (481627/1000000)⟩⟩, ⟨.polynomial 59, [10, 45, 9], ⟨79, true, (98107/250000)⟩⟩, ⟨.polynomial 2, [24, 44, 18], ⟨124, true, (763551/1000000)⟩⟩, ⟨.polynomial 66, [7, 47, 24, 12, 2], ⟨26, true, (11813/125000)⟩⟩, ⟨.polynomial 46, [7, 13, 10, 30, 5], ⟨46, true, (7173/31250)⟩⟩]
def state43 : List Endpoint := [⟨46, true, (7173/31250)⟩, ⟨26, true, (11813/125000)⟩, ⟨124, true, (763551/1000000)⟩, ⟨79, true, (98107/250000)⟩, ⟨79, false, (481627/1000000)⟩, ⟨469, false, (523939/1000000)⟩, ⟨17, false, (112851/250000)⟩, ⟨146, false, (410821/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 7, [8, 44, 0, 45, 7], ⟨47, true, (42561/200000)⟩⟩, ⟨.polynomial 9, [3, 45, 28, 46, 8], ⟨247, true, (15493/62500)⟩⟩, ⟨.polynomial 67, [3, 23, 2, 49, 14], ⟨16, true, (120133/1000000)⟩⟩, ⟨.polynomial 62, [3, 49, 52, 30, 8], ⟨26, true, (99581/1000000)⟩⟩, ⟨.polynomial 63, [1, 48, 18, 25, 22], ⟨167, true, (165553/1000000)⟩⟩, ⟨.polynomial 60, [5, 35, 54, 26, 10], ⟨16, true, (64083/500000)⟩⟩, ⟨.polynomial 51, [5, 25, 9, 51, 12], ⟨479, true, (79307/500000)⟩⟩, ⟨.polynomial 55, [5, 23, 55, 0, 17], ⟨457, true, (3871/31250)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (3871/31250)⟩, ⟨479, true, (79307/500000)⟩, ⟨16, true, (64083/500000)⟩, ⟨167, true, (165553/1000000)⟩, ⟨26, true, (99581/1000000)⟩, ⟨16, true, (120133/1000000)⟩, ⟨247, true, (15493/62500)⟩, ⟨47, true, (42561/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨457, true, (3871/31250)⟩, ⟨16, true, (64083/500000)⟩, ⟨167, true, (165553/1000000)⟩, ⟨26, true, (99581/1000000)⟩, ⟨247, true, (15493/62500)⟩, ⟨47, true, (42561/200000)⟩, ⟨46, true, (7173/31250)⟩, ⟨14, true, (177629/250000)⟩, ⟨67, true, (55333/500000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 2, 3, 4, 6, 7, 8, 16, 22, 49, 51, 52, 53, 56, 58] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [10, 5, 12], ⟨17, false, (27949/62500)⟩⟩, ⟨.polynomial 28, [2, 9, 3], ⟨17, true, (80877/200000)⟩⟩, ⟨.polynomial 34, [14, 13, 4], ⟨146, true, (351553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,4, true⟩, [13, 0, 4, 9, 13], ⟨46, false, (27327/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,1, true⟩, [14, 16, 2, 9, 14], ⟨147, false, (135799/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [4, 7, 13, 6, 12, 10], ⟨46, true, (29603/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, true⟩, [5, 8, 14, 7, 16, 1], ⟨146, false, (194877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [16, 7, 20, 11, 10, 1, 21], ⟨67, true, (56783/500000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (56783/500000)⟩, ⟨146, false, (194877/500000)⟩, ⟨46, true, (29603/125000)⟩, ⟨147, false, (135799/1000000)⟩, ⟨46, false, (27327/100000)⟩, ⟨146, true, (351553/1000000)⟩, ⟨17, true, (80877/200000)⟩, ⟨17, false, (27949/62500)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,6, false⟩, [1, 10, 19, 20, 4, 9], ⟨67, false, (56139/500000)⟩⟩]
def state46 : List Endpoint := [⟨67, false, (56139/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 1) (u := 0) (low := (56783/500000)) (high := (56139/500000))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppmmm
