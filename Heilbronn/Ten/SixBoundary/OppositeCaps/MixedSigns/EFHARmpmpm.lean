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

/-! The scalar contradiction of the HA/EF route Rmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmpm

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb22 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,5,2) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf22 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,5,6) true
    change 0 < sarea (W 0) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (0,5,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨146, false, (32841971/62750000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,8) true (70528599/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((70528599/125500000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 1 true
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [[(-1,[126, 79]), (-1,[169, 27]), (1,[269, 17]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [[(-1,[145, 69]), (1,[156, 49]), (-1,[146, 59]), (-1,[456, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(-1,[145]), (1,[149]), (1,[459]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,3,5,6,7⟩
def clause : Clause := [[(-1,[345, 467]), (-1,[346, 457]), (1,[347, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,6,7,8⟩
def clause : Clause := [[(-1,[346, 478]), (1,[347, 468]), (-1,[348, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 44, 42], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [4, 28, 24], ⟨347, false, (284329/1000000)⟩⟩, ⟨.polynomial 2, [57, 47, 55, 51, 13], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 3, [52, 45, 51, 47, 9], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 4, [59, 39, 57, 43, 20], ⟨123, true, (25717/250000)⟩⟩, ⟨.polynomial 5, [60, 31, 54, 43, 15], ⟨235, true, (103043/1000000)⟩⟩, ⟨.polynomial 6, [42, 27, 41, 29, 7], ⟨247, true, (63581/500000)⟩⟩, ⟨.polynomial 7, [38, 28, 37, 30, 8], ⟨347, true, (60049/500000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (60049/500000)⟩, ⟨247, true, (63581/500000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨123, true, (25717/250000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (32903/125000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 27, 37, 29, 6], ⟨148, true, (43733/250000)⟩⟩, ⟨.polynomial 9, [58, 32, 56, 36, 12], ⟨57, true, (159901/1000000)⟩⟩, ⟨.polynomial 10, [38, 33, 37, 34, 13], ⟨157, true, (159901/1000000)⟩⟩, ⟨.polynomial 11, [57, 43, 53, 46, 25], ⟨146, true, (163771/1000000)⟩⟩, ⟨.polynomial 12, [57, 44, 54, 46, 26], ⟨156, true, (3391/25000)⟩⟩, ⟨.polynomial 13, [48, 30, 45, 33, 13], ⟨129, true, (102567/1000000)⟩⟩, ⟨.polynomial 14, [42, 31, 39, 32, 13], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 15, [40, 58, 32, 64, 0, 59, 21], ⟨369, true, (65583/500000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (65583/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (102567/1000000)⟩, ⟨156, true, (3391/25000)⟩, ⟨146, true, (163771/1000000)⟩, ⟨157, true, (159901/1000000)⟩, ⟨57, true, (159901/1000000)⟩, ⟨148, true, (43733/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 58, 40, 68, 51, 60, 20], ⟨46, true, (2887/25000)⟩⟩, ⟨.polynomial 17, [53, 58, 41, 68, 52, 60, 21], ⟨49, true, (56923/200000)⟩⟩, ⟨.polynomial 18, [1, 4, 58, 53, 0, 50, 32], ⟨469, true, (38461/200000)⟩⟩, ⟨.polynomial 19, [63, 5, 59, 53, 62, 51, 33], ⟨569, true, (9853/62500)⟩⟩, ⟨.polynomial 20, [69, 41, 65, 12, 68, 43, 22], ⟨47, true, (1938/15625)⟩⟩, ⟨.polynomial 21, [76, 8, 15, 63, 70, 53, 36], ⟨136, true, (2589/25000)⟩⟩, ⟨.polynomial 22, [18, 62, 6], ⟨39, true, (84529/250000)⟩⟩, ⟨.polynomial 23, [2, 13, 46], ⟨45, true, (376933/1000000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (376933/1000000)⟩, ⟨39, true, (84529/250000)⟩, ⟨136, true, (2589/25000)⟩, ⟨47, true, (1938/15625)⟩, ⟨569, true, (9853/62500)⟩, ⟨469, true, (38461/200000)⟩, ⟨49, true, (56923/200000)⟩, ⟨46, true, (2887/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 66, 12], ⟨14, true, (372251/1000000)⟩⟩, ⟨.polynomial 25, [69, 67, 12], ⟨15, true, (8041/25000)⟩⟩, ⟨.polynomial 26, [70, 66, 6], ⟨59, true, (10739/31250)⟩⟩, ⟨.polynomial 27, [20, 60, 50], ⟨245, true, (156581/500000)⟩⟩, ⟨.polynomial 28, [20, 55, 51], ⟨345, true, (153049/500000)⟩⟩, ⟨.polynomial 29, [52, 50, 18], ⟨145, true, (345901/1000000)⟩⟩, ⟨.polynomial 30, [3, 43], ⟨259, true, (150297/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨13, true, (8041/25000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (8041/25000)⟩, ⟨259, true, (150297/1000000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨345, true, (153049/500000)⟩, ⟨245, true, (156581/500000)⟩, ⟨59, true, (10739/31250)⟩, ⟨15, true, (8041/25000)⟩, ⟨14, true, (372251/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [2], ⟨134, false, (654099/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (346951/500000)⟩⟩, ⟨.polynomial 34, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 67, 77, 87, 12, 72, 20], ⟨369, true, (9491/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [50, 68, 78, 88, 12, 8, 6], ⟨456, true, (333871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [51, 69, 79, 89, 12, 72], ⟨146, true, (183781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [52, 70, 80, 90, 12, 72], ⟨156, true, (144789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [53, 71, 81, 91, 12, 8, 57], ⟨569, true, (79539/500000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (79539/500000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨146, true, (183781/1000000)⟩, ⟨456, true, (333871/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (346951/500000)⟩, ⟨134, false, (654099/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (79539/500000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨146, true, (183781/1000000)⟩, ⟨456, true, (333871/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (346951/500000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (8041/25000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨345, true, (153049/500000)⟩, ⟨245, true, (156581/500000)⟩, ⟨39, true, (84529/250000)⟩, ⟨136, true, (2589/25000)⟩, ⟨469, true, (38461/200000)⟩, ⟨46, true, (2887/25000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, true, (60049/500000)⟩, ⟨123, true, (25717/250000)⟩, ⟨25, true, (32903/125000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 17, 18, 21, 23, 31, 32, 35, 37, 38, 41, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 84, 89, 90, 91, 92, 93, 94, 95] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [23, 0, 50, 53, 54, 12], ⟨36, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [24, 1, 51, 54, 27, 10, 37], ⟨146, false, (478933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [25, 2, 52, 55, 26, 36], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [25, 42, 43, 20, 2, 18, 56], ⟨67, true, (51617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [26, 43, 44, 21, 45, 13], ⟨157, true, (17313/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [27, 44, 45, 22, 9, 19, 5], ⟨679, true, (80849/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [27, 1, 43, 45, 65, 25, 64], ⟨27, true, (6171/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, false⟩, [28, 2, 44, 46, 33, 31], ⟨17, false, (153009/250000)⟩⟩]
def state5 : List Endpoint := [⟨17, false, (153009/250000)⟩, ⟨27, true, (6171/31250)⟩, ⟨679, true, (80849/500000)⟩, ⟨157, true, (17313/100000)⟩, ⟨67, true, (51617/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (478933/1000000)⟩, ⟨36, true, (122281/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [29, 3, 45, 47, 19, 54], ⟨247, true, (66427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [30, 4, 46, 48, 19, 52], ⟨347, true, (124613/1000000)⟩⟩, ⟨.polynomial 35, [9, 60, 14], ⟨39, true, (367137/1000000)⟩⟩, ⟨.polynomial 36, [26, 63, 13], ⟨14, true, (392261/1000000)⟩⟩, ⟨.polynomial 0, [65, 64, 13], ⟨15, true, (330789/1000000)⟩⟩, ⟨.polynomial 37, [66, 63, 13], ⟨59, true, (172539/500000)⟩⟩, ⟨.polynomial 38, [10, 64, 8], ⟨79, true, (89483/250000)⟩⟩, ⟨.polynomial 39, [6, 60, 54], ⟨245, true, (159427/500000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (159427/500000)⟩, ⟨79, true, (89483/250000)⟩, ⟨59, true, (172539/500000)⟩, ⟨15, true, (330789/1000000)⟩, ⟨14, true, (392261/1000000)⟩, ⟨39, true, (367137/1000000)⟩, ⟨347, true, (124613/1000000)⟩, ⟨247, true, (66427/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [6, 56, 55], ⟨345, true, (310613/1000000)⟩⟩, ⟨.polynomial 40, [56, 54, 12], ⟨145, true, (35913/100000)⟩⟩, ⟨.polynomial 41, [78, 6, 76, 73, 46], ⟨24, true, (174861/1000000)⟩⟩, ⟨.polynomial 2, [79, 6, 77, 73, 47], ⟨25, true, (270521/1000000)⟩⟩, ⟨.polynomial 42, [74, 70, 9, 73, 43], ⟨36, true, (12637/100000)⟩⟩, ⟨.polynomial 43, [70, 62, 39, 4, 28], ⟨235, true, (124157/1000000)⟩⟩, ⟨.polynomial 6, [6, 59, 68, 61, 43], ⟨247, true, (133803/1000000)⟩⟩, ⟨.polynomial 7, [6, 60, 66, 62, 44], ⟨347, true, (25073/200000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (25073/200000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨235, true, (124157/1000000)⟩, ⟨36, true, (12637/100000)⟩, ⟨25, true, (270521/1000000)⟩, ⟨24, true, (174861/1000000)⟩, ⟨145, true, (35913/100000)⟩, ⟨345, true, (310613/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [4, 62, 10, 8, 51], ⟨259, true, (48981/250000)⟩⟩, ⟨.polynomial 45, [79, 7, 12, 8, 31], ⟨45, true, (422203/1000000)⟩⟩, ⟨.polynomial 9, [80, 65, 0, 66, 48], ⟨57, true, (188217/1000000)⟩⟩, ⟨.polynomial 10, [68, 66, 67, 9, 49], ⟨157, true, (87873/500000)⟩⟩, ⟨.polynomial 11, [16, 72, 80, 74, 59], ⟨146, true, (7523/40000)⟩⟩, ⟨.polynomial 46, [17, 63, 80, 11, 53], ⟨149, true, (105879/1000000)⟩⟩, ⟨.polynomial 13, [76, 63, 74, 0, 28], ⟨129, true, (57293/500000)⟩⟩, ⟨.polynomial 14, [72, 64, 44, 65, 28], ⟨139, true, (3993/31250)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (3993/31250)⟩, ⟨129, true, (57293/500000)⟩, ⟨149, true, (105879/1000000)⟩, ⟨146, true, (7523/40000)⟩, ⟨157, true, (87873/500000)⟩, ⟨57, true, (188217/1000000)⟩, ⟨45, true, (422203/1000000)⟩, ⟨259, true, (48981/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [15, 84, 14, 11, 75, 85, 38], ⟨46, true, (166247/1000000)⟩⟩, ⟨.polynomial 48, [77, 18, 66, 26, 2, 29, 25], ⟨269, true, (51861/500000)⟩⟩, ⟨.polynomial 17, [18, 85, 16, 90, 80, 20, 59], ⟨125, true, (88447/250000)⟩⟩, ⟨.polynomial 49, [17, 85, 6, 21, 38, 86, 60], ⟨156, true, (15411/100000)⟩⟩, ⟨.polynomial 19, [89, 5, 86, 1, 22, 80, 67], ⟨569, true, (174549/1000000)⟩⟩, ⟨.polynomial 20, [91, 74, 24, 13, 45, 76, 43], ⟨47, true, (173859/1000000)⟩⟩, ⟨.polynomial 50, [87, 10, 84, 78, 56, 77, 45], ⟨257, true, (5423/50000)⟩⟩, ⟨.polynomial 51, [96, 89, 5], ⟨29, true, (144861/500000)⟩⟩]
def state9 : List Endpoint := [⟨29, true, (144861/500000)⟩, ⟨257, true, (5423/50000)⟩, ⟨47, true, (173859/1000000)⟩, ⟨569, true, (174549/1000000)⟩, ⟨156, true, (15411/100000)⟩, ⟨125, true, (88447/250000)⟩, ⟨269, true, (51861/500000)⟩, ⟨46, true, (166247/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨29, true, (144861/500000)⟩, ⟨257, true, (5423/50000)⟩, ⟨47, true, (173859/1000000)⟩, ⟨569, true, (174549/1000000)⟩, ⟨156, true, (15411/100000)⟩, ⟨46, true, (166247/1000000)⟩, ⟨139, true, (3993/31250)⟩, ⟨146, true, (7523/40000)⟩, ⟨157, true, (87873/500000)⟩, ⟨57, true, (188217/1000000)⟩, ⟨259, true, (48981/250000)⟩, ⟨347, true, (25073/200000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨235, true, (124157/1000000)⟩, ⟨36, true, (12637/100000)⟩, ⟨24, true, (174861/1000000)⟩, ⟨59, true, (172539/500000)⟩, ⟨369, true, (9491/62500)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 21, 26, 44, 45, 56, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [14, 47, 17], ⟨39, true, (185613/500000)⟩⟩, ⟨.polynomial 23, [3, 10, 38], ⟨45, true, (113769/250000)⟩⟩, ⟨.polynomial 52, [0, 26, 20], ⟨59, false, (316627/500000)⟩⟩, ⟨.polynomial 52, [1, 19, 21], ⟨49, true, (275577/500000)⟩⟩, ⟨.polynomial 24, [9, 53, 11], ⟨14, true, (223661/500000)⟩⟩, ⟨.polynomial 25, [55, 54, 9], ⟨15, true, (34011/100000)⟩⟩, ⟨.polynomial 26, [56, 53, 9], ⟨59, true, (360549/1000000)⟩⟩, ⟨.polynomial 27, [19, 8, 44], ⟨245, true, (335263/1000000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (335263/1000000)⟩, ⟨59, true, (360549/1000000)⟩, ⟨15, true, (34011/100000)⟩, ⟨14, true, (223661/500000)⟩, ⟨49, true, (275577/500000)⟩, ⟨59, false, (316627/500000)⟩, ⟨45, true, (113769/250000)⟩, ⟨39, true, (185613/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [0, 18, 26], ⟨249, true, (282187/1000000)⟩⟩, ⟨.polynomial 28, [20, 47, 46], ⟨345, true, (62273/200000)⟩⟩, ⟨.polynomial 29, [47, 45, 18], ⟨145, true, (180873/500000)⟩⟩, ⟨.polynomial 54, [0, 29, 44], ⟨149, true, (102873/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (34011/100000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (319127/500000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (137727/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [45, 57, 64, 68, 14, 59, 21], ⟨369, true, (160163/1000000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (160163/1000000)⟩, ⟨135, false, (137727/200000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (34011/100000)⟩, ⟨149, true, (102873/500000)⟩, ⟨145, true, (180873/500000)⟩, ⟨345, true, (62273/200000)⟩, ⟨249, true, (282187/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [46, 58, 65, 69, 14, 8, 5], ⟨456, true, (73331/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [47, 59, 66, 70, 12, 60], ⟨146, true, (199889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [48, 60, 67, 71, 20, 30, 53], ⟨467, true, (59553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [49, 61, 68, 72, 15, 10, 7], ⟨469, true, (148133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [50, 62, 69, 73, 29, 21, 28], ⟨567, true, (35003/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [44, 25, 70, 71, 36, 13, 64], ⟨246, true, (48211/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [45, 26, 71, 72, 74, 12, 63], ⟨346, true, (309297/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [20, 26, 70, 73, 74, 22], ⟨36, true, (66153/500000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (66153/500000)⟩, ⟨346, true, (309297/1000000)⟩, ⟨246, true, (48211/200000)⟩, ⟨567, true, (35003/250000)⟩, ⟨469, true, (148133/500000)⟩, ⟨467, true, (59553/500000)⟩, ⟨146, true, (199889/1000000)⟩, ⟨456, true, (73331/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [21, 27, 71, 74, 50, 42], ⟨456, false, (523901/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [22, 28, 72, 75, 50, 14, 13], ⟨146, false, (224239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [48, 63, 64, 37, 77, 24], ⟨57, true, (194717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 64, 65, 38, 66, 16], ⟨157, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [49, 0, 63, 65, 20, 71], ⟨247, true, (17067/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [4, 8, 10, 66, 19, 6], ⟨347, true, (125691/1000000)⟩⟩, ⟨.polynomial 35, [6, 77, 14], ⟨39, true, (385469/1000000)⟩⟩, ⟨.polynomial 55, [33, 4, 68], ⟨45, true, (57697/125000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (57697/125000)⟩, ⟨39, true, (385469/1000000)⟩, ⟨347, true, (125691/1000000)⟩, ⟨247, true, (17067/125000)⟩, ⟨157, true, (176263/1000000)⟩, ⟨57, true, (194717/1000000)⟩, ⟨146, false, (224239/500000)⟩, ⟨456, false, (523901/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [37, 81, 14], ⟨14, true, (7174/15625)⟩⟩, ⟨.polynomial 56, [38, 80, 13], ⟨49, true, (555513/1000000)⟩⟩, ⟨.polynomial 39, [5, 35, 71], ⟨245, true, (84499/250000)⟩⟩, ⟨.polynomial 1, [5, 73, 72], ⟨345, true, (311691/1000000)⟩⟩, ⟨.polynomial 40, [73, 71, 8], ⟨145, true, (362263/1000000)⟩⟩, ⟨.polynomial 41, [92, 4, 91, 89, 64], ⟨24, true, (46071/250000)⟩⟩, ⟨.polynomial 42, [89, 85, 7, 88, 35], ⟨36, true, (134397/1000000)⟩⟩, ⟨.polynomial 57, [94, 78, 26, 52, 67], ⟨123, true, (104377/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (104377/1000000)⟩, ⟨36, true, (134397/1000000)⟩, ⟨24, true, (46071/250000)⟩, ⟨145, true, (362263/1000000)⟩, ⟨345, true, (311691/1000000)⟩, ⟨245, true, (84499/250000)⟩, ⟨49, true, (555513/1000000)⟩, ⟨14, true, (7174/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨123, true, (104377/1000000)⟩, ⟨36, true, (134397/1000000)⟩, ⟨24, true, (46071/250000)⟩, ⟨145, true, (362263/1000000)⟩, ⟨345, true, (311691/1000000)⟩, ⟨245, true, (84499/250000)⟩, ⟨49, true, (555513/1000000)⟩, ⟨45, true, (57697/125000)⟩, ⟨146, false, (224239/500000)⟩, ⟨456, false, (523901/1000000)⟩, ⟨346, true, (309297/1000000)⟩, ⟨246, true, (48211/200000)⟩, ⟨467, true, (59553/500000)⟩, ⟨456, true, (73331/200000)⟩, ⟨369, true, (160163/1000000)⟩, ⟨135, false, (137727/200000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (34011/100000)⟩, ⟨149, true, (102873/500000)⟩, ⟨59, true, (360549/1000000)⟩, ⟨15, true, (34011/100000)⟩, ⟨29, true, (144861/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 14, 15, 17, 18, 21, 23, 24, 25, 26, 27, 28, 33, 34, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [50, 43, 0, 4, 16], ⟨235, true, (2563/20000)⟩⟩, ⟨.polynomial 6, [6, 40, 48, 42, 26], ⟨247, true, (4281/31250)⟩⟩, ⟨.polynomial 58, [6, 14, 12, 43, 11], ⟨347, true, (25153/200000)⟩⟩, ⟨.polynomial 9, [58, 44, 10, 45, 29], ⟨57, true, (196003/1000000)⟩⟩, ⟨.polynomial 10, [47, 45, 46, 7, 30], ⟨157, true, (35273/200000)⟩⟩, ⟨.polynomial 59, [22, 23, 57, 50, 34], ⟨139, true, (147499/1000000)⟩⟩, ⟨.polynomial 13, [53, 42, 52, 24, 14], ⟨129, true, (143077/1000000)⟩⟩, ⟨.polynomial 47, [11, 60, 10, 8, 52, 61, 22], ⟨46, true, (86231/500000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (86231/500000)⟩, ⟨129, true, (143077/1000000)⟩, ⟨139, true, (147499/1000000)⟩, ⟨157, true, (35273/200000)⟩, ⟨57, true, (196003/1000000)⟩, ⟨347, true, (25153/200000)⟩, ⟨247, true, (4281/31250)⟩, ⟨235, true, (2563/20000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [13, 60, 11, 29, 55, 27, 36], ⟨125, true, (370503/1000000)⟩⟩, ⟨.polynomial 60, [56, 60, 55, 15, 20, 61, 42], ⟨146, true, (6467/31250)⟩⟩, ⟨.polynomial 49, [13, 61, 0, 29, 23, 62, 38], ⟨156, true, (84831/500000)⟩⟩, ⟨.polynomial 19, [65, 4, 62, 2, 30, 57, 45], ⟨569, true, (187569/1000000)⟩⟩, ⟨.polynomial 61, [30, 69, 64, 23, 18, 58, 41], ⟨269, true, (123793/1000000)⟩⟩, ⟨.polynomial 20, [68, 52, 33, 10, 30, 54, 28], ⟨47, true, (179577/1000000)⟩⟩, ⟨.polynomial 50, [64, 9, 61, 56, 14, 55, 30], ⟨257, true, (55731/500000)⟩⟩, ⟨.polynomial 51, [72, 66, 2], ⟨29, true, (309793/1000000)⟩⟩]
def state16 : List Endpoint := [⟨29, true, (309793/1000000)⟩, ⟨257, true, (55731/500000)⟩, ⟨47, true, (179577/1000000)⟩, ⟨269, true, (123793/1000000)⟩, ⟨569, true, (187569/1000000)⟩, ⟨156, true, (84831/500000)⟩, ⟨146, true, (6467/31250)⟩, ⟨125, true, (370503/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [17, 67, 30], ⟨39, true, (9689/25000)⟩⟩, ⟨.polynomial 23, [3, 13, 58], ⟨45, true, (23429/50000)⟩⟩, ⟨.polynomial 52, [0, 46, 40], ⟨59, false, (2479/4000)⟩⟩, ⟨.polynomial 52, [1, 38, 41], ⟨49, true, (580129/1000000)⟩⟩, ⟨.polynomial 24, [12, 73, 10], ⟨14, true, (236203/500000)⟩⟩, ⟨.polynomial 25, [75, 74, 10], ⟨15, true, (177831/500000)⟩⟩, ⟨.polynomial 26, [76, 73, 10], ⟨59, true, (373569/1000000)⟩⟩, ⟨.polynomial 27, [21, 8, 64], ⟨245, true, (170727/500000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (170727/500000)⟩, ⟨59, true, (373569/1000000)⟩, ⟨15, true, (177831/500000)⟩, ⟨14, true, (236203/500000)⟩, ⟨49, true, (580129/1000000)⟩, ⟨59, false, (2479/4000)⟩, ⟨45, true, (23429/50000)⟩, ⟨39, true, (9689/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [21, 66, 65], ⟨345, true, (62353/200000)⟩⟩, ⟨.polynomial 29, [66, 64, 20], ⟨145, true, (72473/200000)⟩⟩, ⟨.polynomial 54, [0, 48, 63], ⟨149, true, (41273/200000)⟩⟩, ⟨.polynomial 31, [5], ⟨13, true, (177831/500000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (127527/200000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (137647/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [64, 76, 83, 87, 13, 78, 24], ⟨369, true, (1679/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [65, 77, 84, 88, 13, 7, 5], ⟨456, true, (373219/1000000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (373219/1000000)⟩, ⟨369, true, (1679/10000)⟩, ⟨135, false, (137647/200000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (177831/500000)⟩, ⟨149, true, (41273/200000)⟩, ⟨145, true, (72473/200000)⟩, ⟨345, true, (62353/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [66, 78, 85, 89, 18, 30, 71], ⟨467, true, (121017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [67, 79, 86, 90, 29, 18, 28], ⟨567, true, (143529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 23, 87, 88, 36, 10, 81], ⟨246, true, (49739/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [62, 24, 88, 89, 91, 10, 80], ⟨346, true, (154677/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [17, 24, 87, 90, 91, 19], ⟨36, true, (3441/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [18, 25, 88, 91, 67, 59], ⟨456, false, (260141/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [19, 26, 89, 92, 67, 12, 11], ⟨146, false, (441657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [65, 80, 81, 36, 82, 13], ⟨157, true, (35277/200000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (35277/200000)⟩, ⟨146, false, (441657/1000000)⟩, ⟨456, false, (260141/500000)⟩, ⟨36, true, (3441/25000)⟩, ⟨346, true, (154677/500000)⟩, ⟨246, true, (49739/200000)⟩, ⟨567, true, (143529/1000000)⟩, ⟨467, true, (121017/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨157, true, (35277/200000)⟩, ⟨146, false, (441657/1000000)⟩, ⟨456, false, (260141/500000)⟩, ⟨36, true, (3441/25000)⟩, ⟨346, true, (154677/500000)⟩, ⟨246, true, (49739/200000)⟩, ⟨567, true, (143529/1000000)⟩, ⟨467, true, (121017/1000000)⟩, ⟨456, true, (373219/1000000)⟩, ⟨369, true, (1679/10000)⟩, ⟨135, false, (137647/200000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (177831/500000)⟩, ⟨149, true, (41273/200000)⟩, ⟨345, true, (62353/200000)⟩, ⟨245, true, (170727/500000)⟩, ⟨59, true, (373569/1000000)⟩, ⟨15, true, (177831/500000)⟩, ⟨14, true, (236203/500000)⟩, ⟨49, true, (580129/1000000)⟩, ⟨59, false, (2479/4000)⟩, ⟨29, true, (309793/1000000)⟩, ⟨257, true, (55731/500000)⟩, ⟨46, true, (86231/500000)⟩, ⟨235, true, (2563/20000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 32, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [28, 0, 42, 44, 15, 50], ⟨247, true, (4299/31250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [3, 7, 8, 45, 15, 5], ⟨347, true, (31953/250000)⟩⟩, ⟨.polynomial 35, [5, 56, 11], ⟨39, true, (19927/50000)⟩⟩, ⟨.polynomial 39, [2, 25, 47], ⟨245, true, (34203/100000)⟩⟩, ⟨.polynomial 1, [2, 49, 48], ⟨345, true, (78453/250000)⟩⟩, ⟨.polynomial 40, [49, 47, 5], ⟨145, true, (72477/200000)⟩⟩, ⟨.polynomial 41, [68, 24, 67, 65, 40], ⟨24, true, (93077/500000)⟩⟩, ⟨.polynomial 42, [65, 61, 4, 64, 27], ⟨36, true, (139287/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (139287/1000000)⟩, ⟨24, true, (93077/500000)⟩, ⟨145, true, (72477/200000)⟩, ⟨345, true, (78453/250000)⟩, ⟨245, true, (34203/100000)⟩, ⟨39, true, (19927/50000)⟩, ⟨347, true, (31953/250000)⟩, ⟨247, true, (4299/31250)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [70, 54, 20, 32, 43], ⟨123, true, (541/5000)⟩⟩, ⟨.polynomial 43, [62, 55, 0, 4, 20], ⟨235, true, (130503/1000000)⟩⟩, ⟨.polynomial 6, [6, 52, 60, 54, 38], ⟨247, true, (2151/15625)⟩⟩, ⟨.polynomial 58, [6, 18, 15, 55, 13], ⟨347, true, (128289/1000000)⟩⟩, ⟨.polynomial 10, [58, 56, 57, 6, 41], ⟨157, true, (176389/1000000)⟩⟩, ⟨.polynomial 59, [25, 26, 68, 61, 45], ⟨139, true, (152041/1000000)⟩⟩, ⟨.polynomial 13, [64, 53, 63, 27, 15], ⟨129, true, (145417/1000000)⟩⟩, ⟨.polynomial 62, [64, 34, 54, 8, 0, 38, 47], ⟨269, true, (127947/1000000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (127947/1000000)⟩, ⟨129, true, (145417/1000000)⟩, ⟨139, true, (152041/1000000)⟩, ⟨157, true, (176389/1000000)⟩, ⟨347, true, (128289/1000000)⟩, ⟨247, true, (2151/15625)⟩, ⟨235, true, (130503/1000000)⟩, ⟨123, true, (541/5000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [11, 72, 10, 8, 64, 73, 26], ⟨46, true, (175447/1000000)⟩⟩, ⟨.polynomial 17, [13, 72, 11, 38, 67, 33, 48], ⟨125, true, (38717/100000)⟩⟩, ⟨.polynomial 60, [68, 72, 67, 37, 23, 73, 54], ⟨146, true, (53039/250000)⟩⟩, ⟨.polynomial 49, [13, 73, 0, 35, 27, 74, 50], ⟨156, true, (175933/1000000)⟩⟩, ⟨.polynomial 19, [77, 5, 74, 2, 36, 69, 57], ⟨569, true, (97221/500000)⟩⟩, ⟨.polynomial 20, [79, 63, 38, 9, 33, 65, 31], ⟨47, true, (185929/1000000)⟩⟩, ⟨.polynomial 63, [81, 9, 40, 67, 34, 66, 33], ⟨57, true, (19903/100000)⟩⟩, ⟨.polynomial 50, [76, 10, 73, 68, 14, 67, 34], ⟨257, true, (28033/250000)⟩⟩]
def state22 : List Endpoint := [⟨257, true, (28033/250000)⟩, ⟨57, true, (19903/100000)⟩, ⟨47, true, (185929/1000000)⟩, ⟨569, true, (97221/500000)⟩, ⟨156, true, (175933/1000000)⟩, ⟨146, true, (53039/250000)⟩, ⟨125, true, (38717/100000)⟩, ⟨46, true, (175447/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨257, true, (28033/250000)⟩, ⟨57, true, (19903/100000)⟩, ⟨47, true, (185929/1000000)⟩, ⟨569, true, (97221/500000)⟩, ⟨156, true, (175933/1000000)⟩, ⟨146, true, (53039/250000)⟩, ⟨46, true, (175447/1000000)⟩, ⟨269, true, (127947/1000000)⟩, ⟨139, true, (152041/1000000)⟩, ⟨157, true, (176389/1000000)⟩, ⟨347, true, (128289/1000000)⟩, ⟨247, true, (2151/15625)⟩, ⟨235, true, (130503/1000000)⟩, ⟨36, true, (139287/1000000)⟩, ⟨24, true, (93077/500000)⟩, ⟨369, true, (1679/10000)⟩, ⟨59, true, (373569/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 33, 40, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [52, 46, 7], ⟨29, true, (313947/1000000)⟩⟩, ⟨.polynomial 22, [14, 47, 16], ⟨39, true, (400187/1000000)⟩⟩, ⟨.polynomial 23, [4, 3, 38], ⟨45, true, (477959/1000000)⟩⟩, ⟨.polynomial 52, [0, 26, 20], ⟨59, false, (610371/1000000)⟩⟩, ⟨.polynomial 52, [1, 20, 21], ⟨49, true, (18829/31250)⟩⟩, ⟨.polynomial 24, [11, 53, 10], ⟨14, true, (480603/1000000)⟩⟩, ⟨.polynomial 25, [55, 54, 10], ⟨15, true, (361933/1000000)⟩⟩, ⟨.polynomial 26, [56, 53, 10], ⟨59, true, (190221/500000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (190221/500000)⟩, ⟨15, true, (361933/1000000)⟩, ⟨14, true, (480603/1000000)⟩, ⟨49, true, (18829/31250)⟩, ⟨59, false, (610371/1000000)⟩, ⟨45, true, (477959/1000000)⟩, ⟨39, true, (400187/1000000)⟩, ⟨29, true, (313947/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [19, 8, 44], ⟨245, true, (85699/250000)⟩⟩, ⟨.polynomial 28, [19, 46, 45], ⟨345, true, (314289/1000000)⟩⟩, ⟨.polynomial 29, [46, 44, 19], ⟨145, true, (362389/1000000)⟩⟩, ⟨.polynomial 54, [0, 28, 43], ⟨149, true, (206389/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨13, true, (361933/1000000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (637611/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (685711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [44, 56, 63, 67, 13, 58, 23], ⟨369, true, (2681/15625)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (2681/15625)⟩, ⟨135, false, (685711/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (361933/1000000)⟩, ⟨149, true, (206389/1000000)⟩, ⟨145, true, (362389/1000000)⟩, ⟨345, true, (314289/1000000)⟩, ⟨245, true, (85699/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [45, 57, 64, 68, 13, 7, 5], ⟨456, true, (376003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [46, 58, 65, 69, 19, 28, 51], ⟨467, true, (30631/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [47, 59, 66, 70, 19, 18, 27], ⟨567, true, (72283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [41, 23, 67, 68, 33, 10, 61], ⟨246, true, (250227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [42, 24, 68, 69, 71, 10, 60], ⟨346, true, (309709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [17, 24, 67, 70, 71, 19], ⟨36, true, (141679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [18, 25, 68, 71, 47, 39], ⟨456, false, (258837/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [19, 26, 69, 72, 47, 12, 11], ⟨146, false, (218433/500000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (218433/500000)⟩, ⟨456, false, (258837/500000)⟩, ⟨36, true, (141679/1000000)⟩, ⟨346, true, (309709/1000000)⟩, ⟨246, true, (250227/1000000)⟩, ⟨567, true, (72283/500000)⟩, ⟨467, true, (30631/250000)⟩, ⟨456, true, (376003/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [45, 60, 61, 34, 62, 13], ⟨157, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [45, 0, 59, 61, 16, 67], ⟨247, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [3, 7, 8, 62, 16, 5], ⟨347, true, (5201/40000)⟩⟩, ⟨.polynomial 35, [5, 73, 11], ⟨39, true, (406263/1000000)⟩⟩, ⟨.polynomial 39, [2, 28, 64], ⟨245, true, (85731/250000)⟩⟩, ⟨.polynomial 1, [2, 66, 65], ⟨345, true, (12641/40000)⟩⟩, ⟨.polynomial 40, [66, 64, 5], ⟨145, true, (36239/100000)⟩⟩, ⟨.polynomial 41, [85, 25, 84, 82, 57], ⟨24, true, (187309/1000000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (187309/1000000)⟩, ⟨145, true, (36239/100000)⟩, ⟨345, true, (12641/40000)⟩, ⟨245, true, (85731/250000)⟩, ⟨39, true, (406263/1000000)⟩, ⟨347, true, (5201/40000)⟩, ⟨247, true, (2153/15625)⟩, ⟨157, true, (17639/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [82, 78, 4, 81, 28], ⟨36, true, (35651/250000)⟩⟩, ⟨.polynomial 57, [87, 71, 20, 45, 60], ⟨123, true, (110089/1000000)⟩⟩, ⟨.polynomial 43, [79, 72, 0, 4, 20], ⟨235, true, (6591/50000)⟩⟩, ⟨.polynomial 6, [6, 69, 77, 71, 55], ⟨247, true, (137813/1000000)⟩⟩, ⟨.polynomial 58, [6, 18, 15, 72, 13], ⟨347, true, (32609/250000)⟩⟩, ⟨.polynomial 59, [24, 25, 84, 77, 61], ⟨139, true, (153771/1000000)⟩⟩, ⟨.polynomial 13, [80, 69, 79, 26, 14], ⟨129, true, (147017/1000000)⟩⟩, ⟨.polynomial 62, [80, 34, 70, 7, 0, 45, 63], ⟨269, true, (65903/500000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (65903/500000)⟩, ⟨129, true, (147017/1000000)⟩, ⟨139, true, (153771/1000000)⟩, ⟨347, true, (32609/250000)⟩, ⟨247, true, (137813/1000000)⟩, ⟨235, true, (6591/50000)⟩, ⟨123, true, (110089/1000000)⟩, ⟨36, true, (35651/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨269, true, (65903/500000)⟩, ⟨129, true, (147017/1000000)⟩, ⟨139, true, (153771/1000000)⟩, ⟨347, true, (32609/250000)⟩, ⟨247, true, (137813/1000000)⟩, ⟨235, true, (6591/50000)⟩, ⟨123, true, (110089/1000000)⟩, ⟨36, true, (35651/250000)⟩, ⟨24, true, (187309/1000000)⟩, ⟨145, true, (36239/100000)⟩, ⟨345, true, (12641/40000)⟩, ⟨245, true, (85731/250000)⟩, ⟨157, true, (17639/100000)⟩, ⟨246, true, (250227/1000000)⟩, ⟨456, true, (376003/1000000)⟩, ⟨369, true, (2681/15625)⟩, ⟨135, false, (685711/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (361933/1000000)⟩, ⟨59, true, (190221/500000)⟩, ⟨15, true, (361933/1000000)⟩, ⟨14, true, (480603/1000000)⟩, ⟨49, true, (18829/31250)⟩, ⟨29, true, (313947/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 20, 23, 24, 25, 26, 27, 32, 33, 34, 35, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [10, 55, 9, 7, 47, 56, 16], ⟨46, true, (178147/1000000)⟩⟩, ⟨.polynomial 17, [12, 55, 10, 24, 50, 20, 31], ⟨125, true, (393029/1000000)⟩⟩, ⟨.polynomial 60, [51, 55, 50, 24, 15, 56, 37], ⟨146, true, (108011/500000)⟩⟩, ⟨.polynomial 49, [12, 56, 0, 22, 17, 57, 33], ⟨156, true, (44933/250000)⟩⟩, ⟨.polynomial 19, [60, 5, 57, 2, 23, 52, 40], ⟨569, true, (197517/1000000)⟩⟩, ⟨.polynomial 20, [62, 46, 25, 8, 23, 48, 21], ⟨47, true, (189771/1000000)⟩⟩, ⟨.polynomial 63, [64, 18, 27, 50, 24, 49, 23], ⟨57, true, (201149/1000000)⟩⟩, ⟨.polynomial 50, [59, 19, 56, 51, 13, 50, 24], ⟨257, true, (28103/250000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (28103/250000)⟩, ⟨57, true, (201149/1000000)⟩, ⟨47, true, (189771/1000000)⟩, ⟨569, true, (197517/1000000)⟩, ⟨156, true, (44933/250000)⟩, ⟨146, true, (108011/500000)⟩, ⟨125, true, (393029/1000000)⟩, ⟨46, true, (178147/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [67, 61, 8], ⟨29, true, (158903/500000)⟩⟩, ⟨.polynomial 22, [16, 62, 24], ⟨39, true, (101797/250000)⟩⟩, ⟨.polynomial 23, [4, 3, 53], ⟨45, true, (6049/12500)⟩⟩, ⟨.polynomial 52, [0, 41, 35], ⟨59, false, (60441/100000)⟩⟩, ⟨.polynomial 52, [1, 31, 36], ⟨49, true, (307681/500000)⟩⟩, ⟨.polynomial 24, [12, 68, 10], ⟨14, true, (487169/1000000)⟩⟩, ⟨.polynomial 25, [70, 69, 10], ⟨15, true, (91433/250000)⟩⟩, ⟨.polynomial 26, [71, 68, 10], ⟨59, true, (383517/1000000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (383517/1000000)⟩, ⟨15, true, (91433/250000)⟩, ⟨14, true, (487169/1000000)⟩, ⟨49, true, (307681/500000)⟩, ⟨59, false, (60441/100000)⟩, ⟨45, true, (6049/12500)⟩, ⟨39, true, (101797/250000)⟩, ⟨29, true, (158903/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [20, 8, 59], ⟨245, true, (13729/40000)⟩⟩, ⟨.polynomial 28, [20, 61, 60], ⟨345, true, (79109/250000)⟩⟩, ⟨.polynomial 54, [27, 42, 57], ⟨149, true, (20639/100000)⟩⟩, ⟨.polynomial 31, [4], ⟨13, true, (91433/250000)⟩⟩, ⟨.polynomial 32, [29], ⟨134, false, (63761/100000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (170891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [58, 70, 77, 81, 12, 72, 24], ⟨369, true, (86729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [59, 71, 78, 82, 12, 6, 32], ⟨456, true, (377527/1000000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (377527/1000000)⟩, ⟨369, true, (86729/500000)⟩, ⟨135, false, (170891/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (91433/250000)⟩, ⟨149, true, (20639/100000)⟩, ⟨345, true, (79109/250000)⟩, ⟨245, true, (13729/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [60, 72, 79, 83, 18, 28, 65], ⟨467, true, (6169/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [61, 73, 80, 84, 18, 17, 37], ⟨567, true, (145181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 22, 81, 82, 34, 9, 75], ⟨246, true, (251117/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [56, 23, 82, 83, 85, 9, 74], ⟨346, true, (77503/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [16, 23, 81, 84, 85, 18], ⟨36, true, (144153/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [17, 24, 82, 85, 61, 53], ⟨456, false, (20639/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [18, 25, 83, 86, 61, 39, 11], ⟨146, false, (108437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [58, 43, 72, 74, 14, 80], ⟨247, true, (137863/1000000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (137863/1000000)⟩, ⟨146, false, (108437/250000)⟩, ⟨456, false, (20639/40000)⟩, ⟨36, true, (144153/1000000)⟩, ⟨346, true, (77503/250000)⟩, ⟨246, true, (251117/1000000)⟩, ⟨567, true, (145181/1000000)⟩, ⟨467, true, (6169/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [2, 6, 7, 75, 14, 4], ⟨347, true, (131543/1000000)⟩⟩, ⟨.polynomial 35, [4, 86, 10], ⟨39, true, (410611/1000000)⟩⟩, ⟨.polynomial 39, [2, 26, 77], ⟨245, true, (13731/40000)⟩⟩, ⟨.polynomial 1, [2, 79, 78], ⟨345, true, (317543/1000000)⟩⟩, ⟨.polynomial 41, [97, 22, 96, 94, 69], ⟨24, true, (37647/200000)⟩⟩, ⟨.polynomial 42, [94, 90, 3, 93, 25], ⟨36, true, (3617/25000)⟩⟩, ⟨.polynomial 57, [99, 83, 18, 43, 72], ⟨123, true, (27801/250000)⟩⟩, ⟨.polynomial 43, [91, 84, 0, 3, 18], ⟨235, true, (66319/500000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (66319/500000)⟩, ⟨123, true, (27801/250000)⟩, ⟨36, true, (3617/25000)⟩, ⟨24, true, (37647/200000)⟩, ⟨345, true, (317543/1000000)⟩, ⟨245, true, (13731/40000)⟩, ⟨39, true, (410611/1000000)⟩, ⟨347, true, (131543/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨235, true, (66319/500000)⟩, ⟨123, true, (27801/250000)⟩, ⟨36, true, (3617/25000)⟩, ⟨24, true, (37647/200000)⟩, ⟨345, true, (317543/1000000)⟩, ⟨245, true, (13731/40000)⟩, ⟨146, false, (108437/250000)⟩, ⟨456, false, (20639/40000)⟩, ⟨346, true, (77503/250000)⟩, ⟨246, true, (251117/1000000)⟩, ⟨467, true, (6169/50000)⟩, ⟨456, true, (377527/1000000)⟩, ⟨369, true, (86729/500000)⟩, ⟨135, false, (170891/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (91433/250000)⟩, ⟨149, true, (20639/100000)⟩, ⟨59, true, (383517/1000000)⟩, ⟨15, true, (91433/250000)⟩, ⟨14, true, (487169/1000000)⟩, ⟨49, true, (307681/500000)⟩, ⟨29, true, (158903/500000)⟩, ⟨46, true, (178147/1000000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 31, 39, 49, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [5, 42, 50, 44, 28], ⟨247, true, (137871/1000000)⟩⟩, ⟨.polynomial 58, [5, 11, 9, 45, 8], ⟨347, true, (131807/1000000)⟩⟩, ⟨.polynomial 59, [17, 18, 57, 50, 34], ⟨139, true, (154813/1000000)⟩⟩, ⟨.polynomial 13, [53, 42, 52, 19, 9], ⟨129, true, (74037/500000)⟩⟩, ⟨.polynomial 62, [53, 24, 43, 7, 0, 26, 36], ⟨269, true, (67141/500000)⟩⟩, ⟨.polynomial 47, [9, 61, 28, 7, 53, 62, 18], ⟨46, true, (90007/500000)⟩⟩, ⟨.polynomial 17, [11, 61, 29, 27, 56, 23, 37], ⟨125, true, (99127/250000)⟩⟩, ⟨.polynomial 60, [57, 61, 56, 27, 16, 62, 43], ⟨146, true, (682/3125)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (682/3125)⟩, ⟨125, true, (99127/250000)⟩, ⟨46, true, (90007/500000)⟩, ⟨269, true, (67141/500000)⟩, ⟨129, true, (74037/500000)⟩, ⟨139, true, (154813/1000000)⟩, ⟨347, true, (131807/1000000)⟩, ⟨247, true, (137871/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [31, 62, 0, 25, 19, 63, 39], ⟨156, true, (36341/200000)⟩⟩, ⟨.polynomial 19, [66, 5, 63, 2, 26, 58, 46], ⟨569, true, (3983/20000)⟩⟩, ⟨.polynomial 20, [68, 52, 28, 8, 25, 54, 23], ⟨47, true, (96171/500000)⟩⟩, ⟨.polynomial 63, [70, 35, 30, 56, 26, 55, 25], ⟨57, true, (202661/1000000)⟩⟩, ⟨.polynomial 50, [65, 36, 62, 57, 13, 56, 26], ⟨257, true, (56287/500000)⟩⟩, ⟨.polynomial 51, [73, 67, 8], ⟨29, true, (160141/500000)⟩⟩, ⟨.polynomial 22, [16, 68, 26], ⟨39, true, (205569/500000)⟩⟩, ⟨.polynomial 23, [4, 3, 59], ⟨45, true, (488003/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (488003/1000000)⟩, ⟨39, true, (205569/500000)⟩, ⟨29, true, (160141/500000)⟩, ⟨257, true, (56287/500000)⟩, ⟨57, true, (202661/1000000)⟩, ⟨47, true, (96171/500000)⟩, ⟨569, true, (3983/20000)⟩, ⟨156, true, (36341/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [0, 47, 41], ⟨59, false, (600327/1000000)⟩⟩, ⟨.polynomial 52, [1, 34, 42], ⟨49, true, (15563/25000)⟩⟩, ⟨.polynomial 24, [12, 74, 10], ⟨14, true, (245627/500000)⟩⟩, ⟨.polynomial 25, [76, 75, 10], ⟨15, true, (73541/200000)⟩⟩, ⟨.polynomial 26, [77, 74, 10], ⟨59, true, (7703/20000)⟩⟩, ⟨.polynomial 27, [20, 8, 65], ⟨245, true, (68689/200000)⟩⟩, ⟨.polynomial 28, [20, 67, 66], ⟨345, true, (317807/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨13, true, (73541/200000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (73541/200000)⟩, ⟨345, true, (317807/1000000)⟩, ⟨245, true, (68689/200000)⟩, ⟨59, true, (7703/20000)⟩, ⟨15, true, (73541/200000)⟩, ⟨14, true, (245627/500000)⟩, ⟨49, true, (15563/25000)⟩, ⟨59, false, (600327/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [1], ⟨135, false, (682193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [62, 74, 81, 85, 10, 76, 22], ⟨369, true, (174529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [63, 75, 82, 86, 10, 4, 49], ⟨456, true, (378529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [64, 76, 83, 87, 16, 26, 69], ⟨467, true, (24789/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [65, 77, 84, 88, 16, 15, 52], ⟨567, true, (72799/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 20, 85, 86, 32, 7, 79], ⟨246, true, (251813/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [60, 21, 86, 87, 89, 7, 78], ⟨346, true, (62041/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [14, 21, 85, 88, 89, 16], ⟨36, true, (29149/200000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (29149/200000)⟩, ⟨346, true, (62041/200000)⟩, ⟨246, true, (251813/1000000)⟩, ⟨567, true, (72799/500000)⟩, ⟨467, true, (24789/200000)⟩, ⟨456, true, (378529/1000000)⟩, ⟨369, true, (174529/1000000)⟩, ⟨135, false, (682193/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨36, true, (29149/200000)⟩, ⟨346, true, (62041/200000)⟩, ⟨246, true, (251813/1000000)⟩, ⟨567, true, (72799/500000)⟩, ⟨467, true, (24789/200000)⟩, ⟨456, true, (378529/1000000)⟩, ⟨369, true, (174529/1000000)⟩, ⟨135, false, (682193/1000000)⟩, ⟨13, true, (73541/200000)⟩, ⟨345, true, (317807/1000000)⟩, ⟨245, true, (68689/200000)⟩, ⟨59, true, (7703/20000)⟩, ⟨15, true, (73541/200000)⟩, ⟨14, true, (245627/500000)⟩, ⟨49, true, (15563/25000)⟩, ⟨59, false, (600327/1000000)⟩, ⟨29, true, (160141/500000)⟩, ⟨257, true, (56287/500000)⟩, ⟨569, true, (3983/20000)⟩, ⟨46, true, (90007/500000)⟩, ⟨235, true, (66319/500000)⟩, ⟨134, false, (63761/100000)⟩, ⟨149, true, (20639/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 26, 32, 46, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [15, 18, 54, 57, 33, 25], ⟨456, false, (514791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [16, 19, 55, 58, 33, 24, 23], ⟨146, false, (431577/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [30, 26, 44, 46, 12, 52], ⟨247, true, (1379/10000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [2, 6, 7, 47, 12, 4], ⟨347, true, (132557/1000000)⟩⟩, ⟨.polynomial 35, [4, 58, 10], ⟨39, true, (206637/500000)⟩⟩, ⟨.polynomial 39, [2, 22, 49], ⟨245, true, (171737/500000)⟩⟩, ⟨.polynomial 1, [2, 51, 50], ⟨345, true, (318557/1000000)⟩⟩, ⟨.polynomial 41, [68, 20, 67, 66, 41], ⟨24, true, (18881/100000)⟩⟩]
def state37 : List Endpoint := [⟨24, true, (18881/100000)⟩, ⟨345, true, (318557/1000000)⟩, ⟨245, true, (171737/500000)⟩, ⟨39, true, (206637/500000)⟩, ⟨347, true, (132557/1000000)⟩, ⟨247, true, (1379/10000)⟩, ⟨146, false, (431577/1000000)⟩, ⟨456, false, (514791/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [66, 62, 3, 65, 23], ⟨36, true, (36519/250000)⟩⟩, ⟨.polynomial 57, [70, 55, 17, 29, 44], ⟨123, true, (27961/250000)⟩⟩, ⟨.polynomial 43, [63, 56, 0, 3, 31], ⟨235, true, (66567/500000)⟩⟩, ⟨.polynomial 6, [5, 53, 61, 55, 39], ⟨247, true, (27581/200000)⟩⟩, ⟨.polynomial 58, [5, 16, 13, 56, 11], ⟨347, true, (66369/500000)⟩⟩, ⟨.polynomial 59, [21, 35, 68, 61, 45], ⟨139, true, (77677/500000)⟩⟩, ⟨.polynomial 13, [64, 53, 63, 36, 12], ⟨129, true, (148819/1000000)⟩⟩, ⟨.polynomial 64, [34, 64, 71, 17, 13], ⟨26, true, (93053/1000000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (93053/1000000)⟩, ⟨129, true, (148819/1000000)⟩, ⟨139, true, (77677/500000)⟩, ⟨347, true, (66369/500000)⟩, ⟨247, true, (27581/200000)⟩, ⟨235, true, (66567/500000)⟩, ⟨123, true, (27961/250000)⟩, ⟨36, true, (36519/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 62, [65, 30, 55, 8, 1, 35, 48], ⟨269, true, (135783/1000000)⟩⟩, ⟨.polynomial 47, [10, 73, 40, 8, 65, 74, 24], ⟨46, true, (22657/125000)⟩⟩, ⟨.polynomial 17, [12, 73, 41, 34, 68, 29, 49], ⟨125, true, (398541/1000000)⟩⟩, ⟨.polynomial 60, [69, 73, 68, 33, 21, 74, 55], ⟨146, true, (219509/1000000)⟩⟩, ⟨.polynomial 49, [43, 74, 0, 31, 25, 75, 51], ⟨156, true, (182823/1000000)⟩⟩, ⟨.polynomial 19, [78, 6, 75, 2, 32, 70, 58], ⟨569, true, (200097/1000000)⟩⟩, ⟨.polynomial 20, [80, 64, 34, 9, 30, 66, 29], ⟨47, true, (193881/1000000)⟩⟩, ⟨.polynomial 63, [82, 47, 36, 68, 31, 67, 44], ⟨57, true, (25443/125000)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (25443/125000)⟩, ⟨47, true, (193881/1000000)⟩, ⟨569, true, (200097/1000000)⟩, ⟨156, true, (182823/1000000)⟩, ⟨146, true, (219509/1000000)⟩, ⟨125, true, (398541/1000000)⟩, ⟨46, true, (22657/125000)⟩, ⟨269, true, (135783/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [77, 48, 74, 69, 14, 68, 45], ⟨257, true, (28167/250000)⟩⟩, ⟨.polynomial 65, [9, 81, 74], ⟨12, true, (279053/1000000)⟩⟩, ⟨.polynomial 51, [10, 80, 9], ⟨29, true, (80459/250000)⟩⟩, ⟨.polynomial 22, [18, 81, 33], ⟨39, true, (82721/200000)⟩⟩, ⟨.polynomial 23, [5, 4, 72], ⟨45, true, (19617/40000)⟩⟩, ⟨.polynomial 52, [0, 60, 54], ⟨59, false, (119581/200000)⟩⟩, ⟨.polynomial 52, [1, 41, 55], ⟨49, true, (25063/40000)⟩⟩, ⟨.polynomial 24, [13, 87, 11], ⟨14, true, (98753/200000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (98753/200000)⟩, ⟨49, true, (25063/40000)⟩, ⟨59, false, (119581/200000)⟩, ⟨45, true, (19617/40000)⟩, ⟨39, true, (82721/200000)⟩, ⟨29, true, (80459/250000)⟩, ⟨12, true, (279053/1000000)⟩, ⟨257, true, (28167/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨14, true, (98753/200000)⟩, ⟨49, true, (25063/40000)⟩, ⟨59, false, (119581/200000)⟩, ⟨45, true, (19617/40000)⟩, ⟨39, true, (82721/200000)⟩, ⟨29, true, (80459/250000)⟩, ⟨12, true, (279053/1000000)⟩, ⟨257, true, (28167/250000)⟩, ⟨57, true, (25443/125000)⟩, ⟨47, true, (193881/1000000)⟩, ⟨569, true, (200097/1000000)⟩, ⟨156, true, (182823/1000000)⟩, ⟨46, true, (22657/125000)⟩, ⟨26, true, (93053/1000000)⟩, ⟨139, true, (77677/500000)⟩, ⟨347, true, (66369/500000)⟩, ⟨247, true, (27581/200000)⟩, ⟨235, true, (66567/500000)⟩, ⟨24, true, (18881/100000)⟩, ⟨134, false, (63761/100000)⟩, ⟨149, true, (20639/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 24, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [55, 54, 11], ⟨15, true, (368823/1000000)⟩⟩, ⟨.polynomial 26, [56, 53, 11], ⟨59, true, (386097/1000000)⟩⟩, ⟨.polynomial 27, [18, 9, 44], ⟨245, true, (343573/1000000)⟩⟩, ⟨.polynomial 28, [18, 46, 45], ⟨345, true, (159369/500000)⟩⟩, ⟨.polynomial 31, [3], ⟨13, true, (368823/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨135, false, (340631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [41, 53, 60, 19, 10, 55, 20], ⟨369, true, (87591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [42, 54, 61, 20, 10, 4, 28], ⟨456, true, (94781/250000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (94781/250000)⟩, ⟨369, true, (87591/500000)⟩, ⟨135, false, (340631/500000)⟩, ⟨13, true, (368823/1000000)⟩, ⟨345, true, (159369/500000)⟩, ⟨245, true, (343573/1000000)⟩, ⟨59, true, (386097/1000000)⟩, ⟨15, true, (368823/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [43, 55, 62, 21, 17, 24, 48], ⟨467, true, (62141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [44, 56, 63, 22, 17, 16, 31], ⟨567, true, (145849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [38, 21, 64, 65, 28, 7, 58], ⟨246, true, (63061/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [39, 22, 65, 66, 68, 7, 57], ⟨346, true, (4849/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [14, 22, 64, 67, 68, 16], ⟨36, true, (917/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [15, 23, 65, 68, 44, 36], ⟨456, false, (514081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [16, 24, 66, 69, 44, 35, 34], ⟨146, false, (17211/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [41, 37, 55, 57, 12, 63], ⟨247, true, (137921/1000000)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (137921/1000000)⟩, ⟨146, false, (17211/40000)⟩, ⟨456, false, (514081/1000000)⟩, ⟨36, true, (917/6250)⟩, ⟨346, true, (4849/15625)⟩, ⟨246, true, (63061/250000)⟩, ⟨567, true, (145849/1000000)⟩, ⟨467, true, (62141/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [2, 6, 7, 58, 12, 4], ⟨347, true, (66599/500000)⟩⟩, ⟨.polynomial 35, [4, 69, 10], ⟨39, true, (207451/500000)⟩⟩, ⟨.polynomial 39, [2, 25, 60], ⟨245, true, (343589/1000000)⟩⟩, ⟨.polynomial 1, [2, 62, 61], ⟨345, true, (159599/500000)⟩⟩, ⟨.polynomial 41, [78, 20, 26, 77, 52], ⟨24, true, (189187/1000000)⟩⟩, ⟨.polynomial 2, [79, 20, 27, 77, 53], ⟨25, true, (275923/1000000)⟩⟩, ⟨.polynomial 42, [78, 74, 4, 77, 24], ⟨36, true, (146921/1000000)⟩⟩, ⟨.polynomial 57, [81, 67, 18, 40, 56], ⟨123, true, (56111/500000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (56111/500000)⟩, ⟨36, true, (146921/1000000)⟩, ⟨25, true, (275923/1000000)⟩, ⟨24, true, (189187/1000000)⟩, ⟨345, true, (159599/500000)⟩, ⟨245, true, (343589/1000000)⟩, ⟨39, true, (207451/500000)⟩, ⟨347, true, (66599/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [75, 68, 0, 4, 43], ⟨235, true, (33359/250000)⟩⟩, ⟨.polynomial 6, [6, 65, 73, 67, 51], ⟨247, true, (34481/250000)⟩⟩, ⟨.polynomial 58, [6, 17, 14, 68, 12], ⟨347, true, (133309/1000000)⟩⟩, ⟨.polynomial 44, [5, 68, 25, 8, 58], ⟨259, true, (28681/125000)⟩⟩, ⟨.polynomial 59, [23, 48, 81, 74, 58], ⟨139, true, (7783/50000)⟩⟩, ⟨.polynomial 13, [77, 66, 76, 49, 14], ⟨129, true, (149269/1000000)⟩⟩, ⟨.polynomial 64, [42, 77, 84, 19, 15], ⟨26, true, (93697/1000000)⟩⟩, ⟨.polynomial 62, [78, 32, 68, 10, 1, 43, 61], ⟨269, true, (34171/250000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (34171/250000)⟩, ⟨26, true, (93697/1000000)⟩, ⟨129, true, (149269/1000000)⟩, ⟨139, true, (7783/50000)⟩, ⟨259, true, (28681/125000)⟩, ⟨347, true, (133309/1000000)⟩, ⟨247, true, (34481/250000)⟩, ⟨235, true, (33359/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [12, 86, 53, 9, 78, 87, 26], ⟨46, true, (4551/25000)⟩⟩, ⟨.polynomial 17, [14, 86, 54, 38, 81, 31, 62], ⟨125, true, (399771/1000000)⟩⟩, ⟨.polynomial 60, [82, 86, 81, 35, 23, 87, 68], ⟨146, true, (110117/500000)⟩⟩, ⟨.polynomial 49, [56, 87, 0, 33, 27, 88, 64], ⟨156, true, (18347/100000)⟩⟩, ⟨.polynomial 19, [91, 6, 88, 2, 34, 83, 71], ⟨569, true, (200661/1000000)⟩⟩, ⟨.polynomial 20, [93, 77, 36, 10, 32, 79, 31], ⟨47, true, (7793/40000)⟩⟩, ⟨.polynomial 63, [95, 60, 38, 81, 33, 80, 57], ⟨57, true, (102037/500000)⟩⟩, ⟨.polynomial 50, [90, 61, 87, 82, 15, 81, 58], ⟨257, true, (112723/1000000)⟩⟩]
def state45 : List Endpoint := [⟨257, true, (112723/1000000)⟩, ⟨57, true, (102037/500000)⟩, ⟨47, true, (7793/40000)⟩, ⟨569, true, (200661/1000000)⟩, ⟨156, true, (18347/100000)⟩, ⟨146, true, (110117/500000)⟩, ⟨125, true, (399771/1000000)⟩, ⟨46, true, (4551/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨257, true, (112723/1000000)⟩, ⟨57, true, (102037/500000)⟩, ⟨47, true, (7793/40000)⟩, ⟨569, true, (200661/1000000)⟩, ⟨156, true, (18347/100000)⟩, ⟨146, true, (110117/500000)⟩, ⟨46, true, (4551/25000)⟩, ⟨269, true, (34171/250000)⟩, ⟨26, true, (93697/1000000)⟩, ⟨139, true, (7783/50000)⟩, ⟨259, true, (28681/125000)⟩, ⟨347, true, (133309/1000000)⟩, ⟨247, true, (34481/250000)⟩, ⟨235, true, (33359/250000)⟩, ⟨36, true, (146921/1000000)⟩, ⟨24, true, (189187/1000000)⟩, ⟨369, true, (87591/500000)⟩, ⟨59, true, (386097/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨149, true, (20639/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 33, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [8, 52, 45], ⟨12, true, (279697/1000000)⟩⟩, ⟨.polynomial 51, [9, 51, 8], ⟨29, true, (323381/1000000)⟩⟩, ⟨.polynomial 22, [16, 52, 18], ⟨39, true, (415103/1000000)⟩⟩, ⟨.polynomial 23, [5, 4, 43], ⟨45, true, (491899/1000000)⟩⟩, ⟨.polynomial 52, [0, 32, 26], ⟨59, false, (596431/1000000)⟩⟩, ⟨.polynomial 52, [1, 22, 27], ⟨49, true, (157249/250000)⟩⟩, ⟨.polynomial 24, [12, 58, 11], ⟨14, true, (247637/500000)⟩⟩, ⟨.polynomial 25, [60, 59, 11], ⟨15, true, (36947/100000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (36947/100000)⟩, ⟨14, true, (247637/500000)⟩, ⟨49, true, (157249/250000)⟩, ⟨59, false, (596431/1000000)⟩, ⟨45, true, (491899/1000000)⟩, ⟨39, true, (415103/1000000)⟩, ⟨29, true, (323381/1000000)⟩, ⟨12, true, (279697/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 26, [61, 58, 11], ⟨59, true, (386661/1000000)⟩⟩, ⟨.polynomial 27, [21, 9, 49], ⟨245, true, (343647/1000000)⟩⟩, ⟨.polynomial 28, [21, 51, 50], ⟨345, true, (319309/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨13, true, (36947/100000)⟩⟩, ⟨.polynomial 33, [1], ⟨135, false, (680691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [47, 58, 65, 21, 10, 60, 22], ⟨369, true, (87831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [48, 59, 66, 22, 10, 4, 34], ⟨456, true, (37951/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [49, 60, 67, 23, 17, 27, 54], ⟨467, true, (124489/1000000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (124489/1000000)⟩, ⟨456, true, (37951/100000)⟩, ⟨369, true, (87831/500000)⟩, ⟨135, false, (680691/1000000)⟩, ⟨13, true, (36947/100000)⟩, ⟨345, true, (319309/1000000)⟩, ⟨245, true, (343647/1000000)⟩, ⟨59, true, (386661/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [50, 61, 68, 24, 17, 16, 37], ⟨567, true, (146089/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [44, 21, 69, 70, 32, 7, 63], ⟨246, true, (10101/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [45, 22, 70, 71, 73, 7, 62], ⟨346, true, (310417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [14, 22, 69, 72, 73, 16], ⟨36, true, (36829/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [15, 23, 70, 73, 50, 42], ⟨456, false, (256823/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [16, 24, 71, 74, 50, 41, 40], ⟨146, false, (429477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [47, 43, 61, 62, 12, 68], ⟨247, true, (137933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [2, 6, 7, 63, 12, 4], ⟨347, true, (16699/125000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (16699/125000)⟩, ⟨247, true, (137933/1000000)⟩, ⟨146, false, (429477/1000000)⟩, ⟨456, false, (256823/500000)⟩, ⟨36, true, (36829/250000)⟩, ⟨346, true, (310417/1000000)⟩, ⟨246, true, (10101/40000)⟩, ⟨567, true, (146089/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [4, 74, 10], ⟨39, true, (207989/500000)⟩⟩, ⟨.polynomial 39, [2, 25, 65], ⟨245, true, (42957/125000)⟩⟩, ⟨.polynomial 1, [2, 67, 66], ⟨345, true, (39949/125000)⟩⟩, ⟨.polynomial 41, [83, 20, 26, 82, 58], ⟨24, true, (7587/40000)⟩⟩, ⟨.polynomial 42, [82, 78, 3, 81, 23], ⟨36, true, (36863/250000)⟩⟩, ⟨.polynomial 66, [85, 39, 27, 42, 64], ⟨239, true, (46731/500000)⟩⟩, ⟨.polynomial 57, [86, 72, 18, 43, 62], ⟨123, true, (1757/15625)⟩⟩, ⟨.polynomial 43, [80, 73, 0, 4, 49], ⟨235, true, (133619/1000000)⟩⟩]
def state49 : List Endpoint := [⟨235, true, (133619/1000000)⟩, ⟨123, true, (1757/15625)⟩, ⟨239, true, (46731/500000)⟩, ⟨36, true, (36863/250000)⟩, ⟨24, true, (7587/40000)⟩, ⟨345, true, (39949/125000)⟩, ⟨245, true, (42957/125000)⟩, ⟨39, true, (207989/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [6, 71, 78, 72, 57], ⟨247, true, (27587/200000)⟩⟩, ⟨.polynomial 58, [6, 17, 14, 73, 12], ⟨347, true, (133661/1000000)⟩⟩, ⟨.polynomial 59, [22, 53, 85, 78, 63], ⟨139, true, (77919/500000)⟩⟩, ⟨.polynomial 13, [81, 71, 80, 54, 13], ⟨129, true, (74773/500000)⟩⟩, ⟨.polynomial 64, [42, 81, 88, 18, 14], ⟨26, true, (94101/1000000)⟩⟩, ⟨.polynomial 62, [82, 31, 73, 9, 1, 43, 66], ⟨269, true, (68633/500000)⟩⟩, ⟨.polynomial 47, [11, 90, 58, 9, 82, 91, 25], ⟨46, true, (18253/100000)⟩⟩, ⟨.polynomial 17, [13, 90, 59, 37, 85, 30, 67], ⟨125, true, (400771/1000000)⟩⟩]
def state50 : List Endpoint := [⟨125, true, (400771/1000000)⟩, ⟨46, true, (18253/100000)⟩, ⟨269, true, (68633/500000)⟩, ⟨26, true, (94101/1000000)⟩, ⟨129, true, (74773/500000)⟩, ⟨139, true, (77919/500000)⟩, ⟨347, true, (133661/1000000)⟩, ⟨247, true, (27587/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨125, true, (400771/1000000)⟩, ⟨46, true, (18253/100000)⟩, ⟨269, true, (68633/500000)⟩, ⟨26, true, (94101/1000000)⟩, ⟨129, true, (74773/500000)⟩, ⟨139, true, (77919/500000)⟩, ⟨347, true, (133661/1000000)⟩, ⟨247, true, (27587/200000)⟩, ⟨235, true, (133619/1000000)⟩, ⟨123, true, (1757/15625)⟩, ⟨239, true, (46731/500000)⟩, ⟨36, true, (36863/250000)⟩, ⟨24, true, (7587/40000)⟩, ⟨246, true, (10101/40000)⟩, ⟨456, true, (37951/100000)⟩, ⟨369, true, (87831/500000)⟩, ⟨135, false, (680691/1000000)⟩, ⟨13, true, (36947/100000)⟩, ⟨59, true, (386661/1000000)⟩, ⟨15, true, (36947/100000)⟩, ⟨14, true, (247637/500000)⟩, ⟨49, true, (157249/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨149, true, (20639/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 25, 26, 27, 28, 31, 32, 33, 34, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [49, 52, 48, 21, 13, 53, 36], ⟨146, true, (22067/100000)⟩⟩, ⟨.polynomial 49, [25, 53, 0, 19, 15, 54, 33], ⟨156, true, (91931/500000)⟩⟩, ⟨.polynomial 19, [57, 6, 54, 2, 20, 50, 39], ⟨569, true, (6283/31250)⟩⟩, ⟨.polynomial 20, [59, 45, 22, 9, 20, 46, 19], ⟨47, true, (39079/200000)⟩⟩, ⟨.polynomial 63, [61, 29, 24, 48, 21, 47, 26], ⟨57, true, (51097/250000)⟩⟩, ⟨.polynomial 50, [56, 30, 54, 49, 14, 48, 27], ⟨257, true, (28189/250000)⟩⟩, ⟨.polynomial 51, [9, 58, 8], ⟨29, true, (324367/1000000)⟩⟩, ⟨.polynomial 22, [18, 59, 22], ⟨39, true, (208057/500000)⟩⟩]
def state51 : List Endpoint := [⟨39, true, (208057/500000)⟩, ⟨29, true, (324367/1000000)⟩, ⟨257, true, (28189/250000)⟩, ⟨57, true, (51097/250000)⟩, ⟨47, true, (39079/200000)⟩, ⟨569, true, (6283/31250)⟩, ⟨156, true, (91931/500000)⟩, ⟨146, true, (22067/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [4, 3, 51], ⟨45, true, (492783/1000000)⟩⟩, ⟨.polynomial 52, [0, 41, 35], ⟨59, false, (595547/1000000)⟩⟩, ⟨.polynomial 52, [1, 28, 36], ⟨49, true, (157611/250000)⟩⟩, ⟨.polynomial 24, [12, 65, 10], ⟨14, true, (2481/5000)⟩⟩, ⟨.polynomial 25, [67, 66, 10], ⟨15, true, (184931/500000)⟩⟩, ⟨.polynomial 26, [68, 65, 10], ⟨59, true, (24191/62500)⟩⟩, ⟨.polynomial 27, [21, 8, 57], ⟨245, true, (343691/1000000)⟩⟩, ⟨.polynomial 28, [21, 59, 58], ⟨345, true, (319661/1000000)⟩⟩]
def state52 : List Endpoint := [⟨345, true, (319661/1000000)⟩, ⟨245, true, (343691/1000000)⟩, ⟨59, true, (24191/62500)⟩, ⟨15, true, (184931/500000)⟩, ⟨14, true, (2481/5000)⟩, ⟨49, true, (157611/250000)⟩, ⟨59, false, (595547/1000000)⟩, ⟨45, true, (492783/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 31, [3], ⟨13, true, (184931/500000)⟩⟩, ⟨.polynomial 33, [1], ⟨135, false, (680339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [55, 66, 72, 21, 10, 28, 23], ⟨369, true, (176239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [56, 67, 73, 22, 10, 4, 43], ⟨456, true, (189871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [57, 68, 74, 23, 16, 27, 62], ⟨467, true, (124613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [58, 69, 75, 24, 16, 15, 46], ⟨567, true, (73117/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [53, 20, 76, 77, 34, 7, 71], ⟨246, true, (126441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [54, 21, 77, 78, 80, 7, 70], ⟨346, true, (155233/500000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (155233/500000)⟩, ⟨246, true, (126441/500000)⟩, ⟨567, true, (73117/500000)⟩, ⟨467, true, (124613/1000000)⟩, ⟨456, true, (189871/500000)⟩, ⟨369, true, (176239/1000000)⟩, ⟨135, false, (680339/1000000)⟩, ⟨13, true, (184931/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [14, 21, 76, 79, 80, 16], ⟨36, true, (36923/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [15, 22, 77, 80, 59, 51], ⟨456, false, (102677/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [16, 23, 78, 81, 59, 50, 49], ⟨146, false, (428997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [56, 52, 69, 70, 12, 76], ⟨247, true, (137941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, false⟩, [2, 6, 7, 71, 12, 4], ⟨347, true, (133831/1000000)⟩⟩, ⟨.polynomial 35, [4, 81, 10], ⟨39, true, (416931/1000000)⟩⟩, ⟨.polynomial 39, [2, 24, 73], ⟨245, true, (343697/1000000)⟩⟩, ⟨.polynomial 1, [2, 75, 74], ⟨345, true, (319831/1000000)⟩⟩]
def state54 : List Endpoint := [⟨345, true, (319831/1000000)⟩, ⟨245, true, (343697/1000000)⟩, ⟨39, true, (416931/1000000)⟩, ⟨347, true, (133831/1000000)⟩, ⟨247, true, (137941/1000000)⟩, ⟨146, false, (428997/1000000)⟩, ⟨456, false, (102677/200000)⟩, ⟨36, true, (36923/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨345, true, (319831/1000000)⟩, ⟨245, true, (343697/1000000)⟩, ⟨39, true, (416931/1000000)⟩, ⟨146, false, (428997/1000000)⟩, ⟨456, false, (102677/200000)⟩, ⟨346, true, (155233/500000)⟩, ⟨246, true, (126441/500000)⟩, ⟨467, true, (124613/1000000)⟩, ⟨456, true, (189871/500000)⟩, ⟨135, false, (680339/1000000)⟩, ⟨13, true, (184931/500000)⟩, ⟨59, true, (24191/62500)⟩, ⟨15, true, (184931/500000)⟩, ⟨14, true, (2481/5000)⟩, ⟨49, true, (157611/250000)⟩, ⟨59, false, (595547/1000000)⟩, ⟨29, true, (324367/1000000)⟩, ⟨46, true, (18253/100000)⟩, ⟨235, true, (133619/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨149, true, (20639/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (17639/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 5, 6, 8, 9, 11, 12, 14, 15, 18, 19, 20, 21, 22, 25, 33, 40, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [50, 46, 2, 49, 15], ⟨36, true, (7391/50000)⟩⟩, ⟨.polynomial 57, [53, 40, 11, 19, 30], ⟨123, true, (14073/125000)⟩⟩, ⟨.polynomial 43, [47, 41, 0, 2, 21], ⟨235, true, (133729/1000000)⟩⟩, ⟨.polynomial 6, [4, 39, 46, 40, 29], ⟨247, true, (68971/500000)⟩⟩, ⟨.polynomial 58, [4, 11, 9, 41, 8], ⟨347, true, (133873/1000000)⟩⟩, ⟨.polynomial 67, [10, 40, 45, 12, 30], ⟨468, true, (35577/250000)⟩⟩, ⟨.polynomial 13, [49, 39, 48, 26, 9], ⟨129, true, (74857/500000)⟩⟩, ⟨.polynomial 64, [24, 49, 55, 13, 10], ⟨26, true, (9439/100000)⟩⟩]
def state55 : List Endpoint := [⟨26, true, (9439/100000)⟩, ⟨129, true, (74857/500000)⟩, ⟨468, true, (35577/250000)⟩, ⟨347, true, (133873/1000000)⟩, ⟨247, true, (68971/500000)⟩, ⟨235, true, (133729/1000000)⟩, ⟨123, true, (14073/125000)⟩, ⟨36, true, (7391/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [8, 56, 29, 7, 49, 57, 17], ⟨46, true, (182853/1000000)⟩⟩, ⟨.polynomial 17, [10, 56, 30, 25, 52, 20, 37], ⟨125, true, (401429/1000000)⟩⟩, ⟨.polynomial 60, [53, 56, 52, 24, 16, 57, 40], ⟨146, true, (110481/500000)⟩⟩, ⟨.polynomial 49, [32, 57, 0, 22, 19, 58, 39], ⟨156, true, (92063/500000)⟩⟩, ⟨.polynomial 19, [61, 5, 58, 2, 23, 54, 43], ⟨569, true, (100659/500000)⟩⟩, ⟨.polynomial 20, [63, 49, 25, 8, 23, 50, 22], ⟨47, true, (97871/500000)⟩⟩, ⟨.polynomial 63, [65, 36, 27, 52, 24, 51, 33], ⟨57, true, (10229/50000)⟩⟩, ⟨.polynomial 50, [60, 37, 58, 53, 13, 52, 34], ⟨257, true, (14097/125000)⟩⟩]
def state56 : List Endpoint := [⟨257, true, (14097/125000)⟩, ⟨57, true, (10229/50000)⟩, ⟨47, true, (97871/500000)⟩, ⟨569, true, (100659/500000)⟩, ⟨156, true, (92063/500000)⟩, ⟨146, true, (110481/500000)⟩, ⟨125, true, (401429/1000000)⟩, ⟨46, true, (182853/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨257, true, (14097/125000)⟩, ⟨57, true, (10229/50000)⟩, ⟨47, true, (97871/500000)⟩, ⟨569, true, (100659/500000)⟩, ⟨156, true, (92063/500000)⟩, ⟨146, true, (110481/500000)⟩, ⟨46, true, (182853/1000000)⟩, ⟨26, true, (9439/100000)⟩, ⟨468, true, (35577/250000)⟩, ⟨347, true, (133873/1000000)⟩, ⟨247, true, (68971/500000)⟩, ⟨235, true, (133729/1000000)⟩, ⟨59, true, (24191/62500)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (43733/250000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 27, 35, 37, 39, 40, 43, 47, 48, 50, 52, 53, 54, 56, 58, 60, 62, 64, 65, 66, 68] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 21, [31, 4, 11, 28, 30, 25, 19], ⟨136, true, (114231/1000000)⟩⟩, ⟨.polynomial 65, [8, 29, 26], ⟨12, true, (28039/100000)⟩⟩, ⟨.polynomial 23, [4, 3, 24], ⟨45, true, (246661/500000)⟩⟩, ⟨.polynomial 52, [0, 15, 18], ⟨49, true, (315689/500000)⟩⟩, ⟨.polynomial 24, [10, 32, 9], ⟨14, true, (99363/200000)⟩⟩, ⟨.polynomial 25, [34, 33, 9], ⟨15, true, (185063/500000)⟩⟩, ⟨.polynomial 26, [35, 33, 9], ⟨59, true, (193659/500000)⟩⟩, ⟨.polynomial 27, [17, 7, 29], ⟨245, true, (171859/500000)⟩⟩]
def state57 : List Endpoint := [⟨245, true, (171859/500000)⟩, ⟨59, true, (193659/500000)⟩, ⟨15, true, (185063/500000)⟩, ⟨14, true, (99363/200000)⟩, ⟨49, true, (315689/500000)⟩, ⟨45, true, (246661/500000)⟩, ⟨12, true, (28039/100000)⟩, ⟨136, true, (114231/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 28, [17, 31, 30], ⟨345, true, (319873/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨13, true, (185063/500000)⟩⟩, ⟨.polynomial 33, [1], ⟨135, false, (680127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [29, 36, 39, 18, 8, 3, 25], ⟨456, true, (189943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [30, 37, 40, 19, 14, 22, 33], ⟨467, true, (124689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [30, 35, 36, 22, 3, 8, 7], ⟨17, true, (49397/125000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (49397/125000)⟩, ⟨467, true, (124689/1000000)⟩, ⟨456, true, (189943/500000)⟩, ⟨135, false, (680127/1000000)⟩, ⟨13, true, (185063/500000)⟩, ⟨345, true, (319873/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-28039/100000),[])]
def factor1 : Polynomial := [((253339/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-315689/500000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-99363/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-193659/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((63761/100000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((680127/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-43733/250000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((63761/100000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-35577/250000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((310057/500000),[]), (1,[3, 6])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-114231/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-49397/125000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-97871/500000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-124689/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-14097/125000),[])]
def factor22 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor27 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor28 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (28039/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((28039/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (246661/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((246661/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (315689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((315689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (99363/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((99363/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (193659/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((193659/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨134, false, (63761/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((63761/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (680127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((680127/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (43733/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((43733/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (36239/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((36239/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (35577/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((35577/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (189943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((189943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (114231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((114231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (49397/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((49397/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (97871/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((97871/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (124689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((124689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (14097/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((14097/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((21183/100000),(114503/500000)), ((21029/50000),(85697/200000)), ((413341/500000),(859611/1000000)), ((642021/1000000),(650901/1000000)), ((367/625),(384801/500000)), ((677719/1000000),(856059/1000000)), ((69229/500000),(214427/1000000)), ((100509/250000),(122139/250000)), ((32199/50000),(220/251)), ((541613/1000000),(220/251)), ((993841/1000000),1), ((21183/100000),(488541/1000000)), ((31/251),(2173/5000)), ((211/250),1)]

def box0 : Box := [((31/251),(9019/25000)), ((372369/1000000),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(423461/500000)), ((2827/5000),(220/251)), ((3877/6250),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((49503/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(389353/1000000)⟩, ⟨0,1,true,(372369/1000000)⟩, ⟨0,5,true,(610647/1000000)⟩, ⟨1,3,false,(423461/500000)⟩, ⟨2,0,false,(9019/25000)⟩, ⟨2,13,true,(49503/62500)⟩, ⟨3,5,true,(3877/6250)⟩, ⟨4,4,true,(2827/5000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(9019/25000)), ((372369/1000000),(31657/55000)), ((66743/125000),(859611/1000000)), ((23343/55000),(326351/500000)), ((2827/5000),(384801/500000)), ((3877/6250),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((74527/100000),1), ((92239/500000),(534777/1000000)), ((31/251),(2173/5000)), ((49503/62500),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(2173/5000)⟩, ⟨5,2,true,(66743/125000)⟩, ⟨5,11,true,(92239/500000)⟩, ⟨6,2,false,(859611/1000000)⟩, ⟨6,10,true,(74527/100000)⟩, ⟨7,3,false,(326351/500000)⟩, ⟨8,4,false,(384801/500000)⟩, ⟨9,11,false,(534777/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(9019/25000)), ((372369/1000000),(31657/55000)), ((66743/125000),(859611/1000000)), ((23343/55000),(650901/1000000)), ((2827/5000),(384801/500000)), ((3877/6250),(856059/1000000)), ((126953/1000000),(46449/125000)), ((88279/250000),(74593/125000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((74527/100000),1), ((92239/500000),(488541/1000000)), ((31/251),(2173/5000)), ((200523/250000),1)]
def cutGroup2 : List Cut := [⟨10,3,false,(650901/1000000)⟩, ⟨11,5,false,(856059/1000000)⟩, ⟨11,13,true,(200523/250000)⟩, ⟨12,11,false,(488541/1000000)⟩, ⟨13,6,false,(78767/200000)⟩, ⟨14,6,true,(126953/1000000)⟩, ⟨15,6,false,(46449/125000)⟩, ⟨15,7,false,(74593/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(9019/25000)), ((21029/50000),(31657/55000)), ((66743/125000),(859611/1000000)), ((23343/55000),(650901/1000000)), ((2827/5000),(384801/500000)), ((677719/1000000),(856059/1000000)), ((69229/500000),(46449/125000)), ((88279/250000),(74593/125000)), ((589693/1000000),(220/251)), ((541613/1000000),(220/251)), ((74527/100000),1), ((92239/500000),(488541/1000000)), ((31/251),(2173/5000)), ((200523/250000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(10789/20000)⟩, ⟨17,9,true,(19263/40000)⟩, ⟨18,9,true,(4237/8000)⟩, ⟨19,9,true,(541613/1000000)⟩, ⟨20,6,true,(69229/500000)⟩, ⟨21,8,true,(589693/1000000)⟩, ⟨22,1,true,(21029/50000)⟩, ⟨22,5,true,(677719/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(114503/500000)), ((21029/50000),(31657/55000)), ((367/625),(859611/1000000)), ((23343/55000),(650901/1000000)), ((367/625),(384801/500000)), ((677719/1000000),(856059/1000000)), ((69229/500000),(214427/1000000)), ((100509/250000),(122139/250000)), ((32199/50000),(220/251)), ((541613/1000000),(220/251)), ((74527/100000),1), ((92239/500000),(488541/1000000)), ((31/251),(2173/5000)), ((200523/250000),1)]
def cutGroup4 : List Cut := [⟨22,6,false,(229523/1000000)⟩, ⟨22,7,false,(122139/250000)⟩, ⟨23,8,true,(32199/50000)⟩, ⟨24,0,false,(114503/500000)⟩, ⟨24,4,true,(367/625)⟩, ⟨24,6,false,(214427/1000000)⟩, ⟨24,7,true,(100509/250000)⟩, ⟨25,2,true,(367/625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨26,1,false,(85697/200000)⟩, ⟨26,3,true,(642021/1000000)⟩, ⟨26,10,true,(198419/200000)⟩, ⟨27,10,true,(993841/1000000)⟩, ⟨28,13,true,(211/250)⟩, ⟨29,0,true,(21183/100000)⟩, ⟨29,2,true,(413341/500000)⟩, ⟨30,11,true,(21183/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor31.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor31 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCFQ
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  exact coordinate_false p hbox hs hstate58


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmpm
