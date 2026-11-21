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

/-! The scalar contradiction of the HA/EF route Rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpppp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb22 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf22 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb23 := (Bracket.fact (0,5,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (0,5,6) true
    change 0 < sarea (W 0) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb24 := (Bracket.fact (0,5,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨146, false, (32841971/62750000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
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
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (-1,[169, 25]), (1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(1,[25, 579]), (-1,[57, 259]), (-1,[59, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(-1,[134, 67]), (-1,[147, 36]), (1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 9 2 4 1 7
def clause : Clause := [[(-1,[124, 79]), (-1,[147, 29]), (1,[127, 49]), (-1,[247, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.quad (0,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (1,[167, 29]), (-1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 53, 50], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [57, 51, 56, 54, 7], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 2, [64, 42, 61, 46, 18], ⟨123, true, (25717/250000)⟩⟩, ⟨.polynomial 3, [65, 31, 59, 46, 13], ⟨235, true, (103043/1000000)⟩⟩, ⟨.polynomial 4, [45, 27, 44, 29, 5], ⟨247, true, (107447/1000000)⟩⟩, ⟨.polynomial 5, [59, 40, 55, 45, 19], ⟨146, true, (163771/1000000)⟩⟩, ⟨.polynomial 6, [65, 29, 55, 46, 14], ⟨127, true, (106937/500000)⟩⟩, ⟨.polynomial 7, [47, 24, 42, 29, 7], ⟨129, true, (102567/1000000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (102567/1000000)⟩, ⟨127, true, (106937/500000)⟩, ⟨146, true, (163771/1000000)⟩, ⟨247, true, (107447/1000000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨123, true, (25717/250000)⟩, ⟨36, true, (2279/20000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [39, 25, 35, 28, 7], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 9, [44, 60, 26, 69, 1, 62, 15], ⟨269, true, (93081/1000000)⟩⟩, ⟨.polynomial 10, [37, 61, 27, 66, 1, 63, 16], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 11, [52, 61, 37, 69, 51, 64, 15], ⟨46, true, (102369/1000000)⟩⟩, ⟨.polynomial 12, [51, 58, 47, 63, 50, 60, 25], ⟨156, true, (73607/500000)⟩⟩, ⟨.polynomial 13, [66, 5, 59, 52, 64, 48, 27], ⟨569, true, (9853/62500)⟩⟩, ⟨.polynomial 14, [61, 6, 59, 49, 60, 7, 28], ⟨679, true, (127769/1000000)⟩⟩, ⟨.polynomial 15, [75, 38, 52, 69, 67, 55, 16], ⟨27, true, (173647/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (173647/1000000)⟩, ⟨679, true, (127769/1000000)⟩, ⟨569, true, (9853/62500)⟩, ⟨156, true, (73607/500000)⟩, ⟨46, true, (102369/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨269, true, (93081/1000000)⟩, ⟨139, true, (30543/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 39, 35, 56, 53, 10, 17], ⟨267, true, (154449/1000000)⟩⟩, ⟨.polynomial 17, [47, 40, 36, 50, 46, 11, 18], ⟨367, true, (18423/125000)⟩⟩, ⟨.polynomial 18, [2, 70, 55], ⟨25, true, (359647/1000000)⟩⟩, ⟨.polynomial 19, [77, 65, 9], ⟨29, true, (279081/1000000)⟩⟩, ⟨.polynomial 20, [18, 66, 9], ⟨39, true, (84529/250000)⟩⟩, ⟨.polynomial 21, [9, 71, 15], ⟨14, true, (17957/50000)⟩⟩, ⟨.polynomial 22, [75, 72, 9], ⟨15, true, (166607/500000)⟩⟩, ⟨.polynomial 23, [76, 69, 9], ⟨59, true, (10739/31250)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (10739/31250)⟩, ⟨15, true, (166607/500000)⟩, ⟨14, true, (17957/50000)⟩, ⟨39, true, (84529/250000)⟩, ⟨29, true, (279081/1000000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨367, true, (18423/125000)⟩, ⟨267, true, (154449/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 70, 9], ⟨79, true, (313769/1000000)⟩⟩, ⟨.polynomial 25, [62, 18, 46], ⟨125, true, (199937/500000)⟩⟩, ⟨.polynomial 26, [63, 9, 45], ⟨256, true, (340449/1000000)⟩⟩, ⟨.polynomial 27, [2, 40], ⟨279, true, (137229/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (166607/500000)⟩⟩, ⟨.polynomial 29, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,9, false⟩, [45, 67, 82, 14, 43, 35], ⟨79, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [46, 68, 83, 15, 2, 28, 34], ⟨137, false, (290723/500000)⟩⟩]
def state3 : List Endpoint := [⟨137, false, (290723/500000)⟩, ⟨79, false, (279829/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨13, true, (166607/500000)⟩, ⟨279, true, (137229/1000000)⟩, ⟨256, true, (340449/1000000)⟩, ⟨125, true, (199937/500000)⟩, ⟨79, true, (313769/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [47, 69, 84, 16, 9, 6], ⟨157, true, (98807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [48, 70, 85, 17, 81, 25, 53], ⟨179, true, (94289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [48, 69, 84, 92, 13, 76, 25], ⟨369, true, (9491/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [49, 70, 85, 93, 13, 75], ⟨146, true, (180967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [50, 71, 86, 94, 13, 10], ⟨156, true, (31461/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [51, 72, 87, 95, 13, 73, 57], ⟨569, true, (37339/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [52, 73, 88, 96, 13, 10, 4], ⟨679, true, (75299/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [44, 1, 85, 92, 95, 18], ⟨36, true, (122281/1000000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (122281/1000000)⟩, ⟨679, true, (75299/500000)⟩, ⟨569, true, (37339/200000)⟩, ⟨156, true, (31461/200000)⟩, ⟨146, true, (180967/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨179, true, (94289/1000000)⟩, ⟨157, true, (98807/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨36, true, (122281/1000000)⟩, ⟨679, true, (75299/500000)⟩, ⟨569, true, (37339/200000)⟩, ⟨156, true, (31461/200000)⟩, ⟨146, true, (180967/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨157, true, (98807/1000000)⟩, ⟨137, false, (290723/500000)⟩, ⟨79, false, (279829/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨13, true, (166607/500000)⟩, ⟨279, true, (137229/1000000)⟩, ⟨256, true, (340449/1000000)⟩, ⟨29, true, (279081/1000000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨367, true, (18423/125000)⟩, ⟨46, true, (102369/1000000)⟩, ⟨139, true, (30543/250000)⟩, ⟨127, true, (106937/500000)⟩, ⟨247, true, (107447/1000000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨123, true, (25717/250000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 28, 31, 33, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 69, 72, 73, 74, 75, 77, 80, 81, 83, 84, 86, 87, 88, 90, 92, 93, 96, 97, 99, 101, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [26, 2, 55, 60, 32, 23], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [27, 3, 56, 61, 31, 10], ⟨456, false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,1, true⟩, [10, 3, 57, 58, 31, 44, 43], ⟨146, false, (117957/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [28, 9, 21, 53, 57, 51, 50], ⟨347, true, (139423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [3, 43, 19, 49, 21, 44, 41], ⟨179, true, (6043/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [27, 11, 47, 49, 69, 19, 68], ⟨27, true, (213537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [28, 12, 48, 50, 60, 26, 27], ⟨237, true, (96317/1000000)⟩⟩, ⟨.polynomial 30, [1, 66, 57], ⟨25, true, (399537/1000000)⟩⟩]
def state5 : List Endpoint := [⟨25, true, (399537/1000000)⟩, ⟨237, true, (96317/1000000)⟩, ⟨27, true, (213537/1000000)⟩, ⟨179, true, (6043/62500)⟩, ⟨347, true, (139423/1000000)⟩, ⟨146, false, (117957/250000)⟩, ⟨456, false, (53063/100000)⟩, ⟨356, false, (735583/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [8, 63, 13], ⟨39, true, (367137/1000000)⟩⟩, ⟨.polynomial 32, [25, 67, 13], ⟨14, true, (23521/62500)⟩⟩, ⟨.polynomial 0, [70, 68, 13], ⟨15, true, (68661/200000)⟩⟩, ⟨.polynomial 33, [71, 66, 13], ⟨59, true, (74539/200000)⟩⟩, ⟨.polynomial 34, [68, 67, 13], ⟨79, true, (168299/500000)⟩⟩, ⟨.polynomial 35, [63, 31, 19], ⟨125, true, (405681/1000000)⟩⟩, ⟨.polynomial 36, [64, 25, 52], ⟨259, true, (323229/1000000)⟩⟩, ⟨.polynomial 37, [59, 57, 21], ⟨145, true, (284807/1000000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (284807/1000000)⟩, ⟨259, true, (323229/1000000)⟩, ⟨125, true, (405681/1000000)⟩, ⟨79, true, (168299/500000)⟩, ⟨59, true, (74539/200000)⟩, ⟨15, true, (68661/200000)⟩, ⟨14, true, (23521/62500)⟩, ⟨39, true, (367137/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [81, 6, 79, 78, 47], ⟨24, true, (172617/1000000)⟩⟩, ⟨.polynomial 39, [9, 72, 30, 77, 43], ⟨26, true, (11953/125000)⟩⟩, ⟨.polynomial 40, [79, 73, 9, 78, 44], ⟨36, true, (12637/100000)⟩⟩, ⟨.polynomial 41, [8, 69, 78, 5, 54], ⟨157, true, (2019/20000)⟩⟩, ⟨.polynomial 42, [79, 5, 8, 70, 55], ⟨579, true, (46899/500000)⟩⟩, ⟨.polynomial 5, [11, 70, 79, 72, 55], ⟨146, true, (184657/1000000)⟩⟩, ⟨.polynomial 43, [12, 62, 79, 6, 49], ⟨149, true, (46581/500000)⟩⟩, ⟨.polynomial 7, [74, 60, 72, 0, 20], ⟨129, true, (22761/200000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (22761/200000)⟩, ⟨149, true, (46581/500000)⟩, ⟨146, true, (184657/1000000)⟩, ⟨579, true, (46899/500000)⟩, ⟨157, true, (2019/20000)⟩, ⟨36, true, (12637/100000)⟩, ⟨26, true, (11953/125000)⟩, ⟨24, true, (172617/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [73, 12, 61, 16, 0, 84, 51], ⟨269, true, (31213/250000)⟩⟩, ⟨.polynomial 44, [72, 81, 67, 6, 21, 83, 32], ⟨46, true, (5659/50000)⟩⟩, ⟨.polynomial 45, [77, 13, 68, 39, 45, 83, 54], ⟨127, true, (29627/125000)⟩⟩, ⟨.polynomial 12, [13, 82, 76, 15, 39, 84, 60], ⟨156, true, (90387/500000)⟩⟩, ⟨.polynomial 13, [88, 4, 83, 14, 16, 77, 62], ⟨569, true, (191443/1000000)⟩⟩, ⟨.polynomial 46, [77, 2, 13, 22, 76, 79, 53], ⟨247, true, (55787/500000)⟩⟩, ⟨.polynomial 16, [42, 72, 69, 81, 80, 8, 52], ⟨267, true, (168167/1000000)⟩⟩, ⟨.polynomial 47, [92, 73, 20, 27, 41, 75, 55], ⟨47, true, (29233/200000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (29233/200000)⟩, ⟨267, true, (168167/1000000)⟩, ⟨247, true, (55787/500000)⟩, ⟨569, true, (191443/1000000)⟩, ⟨156, true, (90387/500000)⟩, ⟨127, true, (29627/125000)⟩, ⟨46, true, (5659/50000)⟩, ⟨269, true, (31213/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨47, true, (29233/200000)⟩, ⟨267, true, (168167/1000000)⟩, ⟨247, true, (55787/500000)⟩, ⟨569, true, (191443/1000000)⟩, ⟨156, true, (90387/500000)⟩, ⟨127, true, (29627/125000)⟩, ⟨46, true, (5659/50000)⟩, ⟨269, true, (31213/250000)⟩, ⟨146, true, (184657/1000000)⟩, ⟨579, true, (46899/500000)⟩, ⟨157, true, (2019/20000)⟩, ⟨26, true, (11953/125000)⟩, ⟨24, true, (172617/1000000)⟩, ⟨79, true, (168299/500000)⟩, ⟨25, true, (399537/1000000)⟩, ⟨237, true, (96317/1000000)⟩, ⟨27, true, (213537/1000000)⟩, ⟨179, true, (6043/62500)⟩, ⟨456, false, (53063/100000)⟩, ⟨79, false, (279829/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨279, true, (137229/1000000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 19, 24, 25, 26, 27, 30, 40, 41, 43, 52, 54, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [11, 53, 44], ⟨12, true, (35203/125000)⟩⟩, ⟨.polynomial 19, [12, 51, 8], ⟨29, true, (78369/250000)⟩⟩, ⟨.polynomial 49, [2, 56, 42], ⟨45, true, (66433/200000)⟩⟩, ⟨.polynomial 21, [9, 56, 11], ⟨14, true, (390837/1000000)⟩⟩, ⟨.polynomial 22, [59, 57, 8], ⟨15, true, (183387/500000)⟩⟩, ⟨.polynomial 23, [60, 55, 8], ⟨59, true, (377443/1000000)⟩⟩, ⟨.polynomial 25, [51, 11, 16], ⟨125, true, (215483/500000)⟩⟩, ⟨.polynomial 26, [52, 8, 43], ⟨256, true, (354167/1000000)⟩⟩]
def state9 : List Endpoint := [⟨256, true, (354167/1000000)⟩, ⟨125, true, (215483/500000)⟩, ⟨59, true, (377443/1000000)⟩, ⟨15, true, (183387/500000)⟩, ⟨14, true, (390837/1000000)⟩, ⟨45, true, (66433/200000)⟩, ⟨29, true, (78369/250000)⟩, ⟨12, true, (35203/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [53, 29, 17], ⟨259, true, (324027/1000000)⟩⟩, ⟨.polynomial 51, [29], ⟨49, true, (99/200)⟩⟩, ⟨.polynomial 52, [30], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 27, [24, 42], ⟨279, true, (73607/500000)⟩⟩, ⟨.polynomial 28, [7], ⟨13, true, (183387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [46, 58, 67, 29, 8, 6], ⟨157, true, (107521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [47, 59, 68, 30, 8, 5], ⟨579, true, (18909/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [47, 59, 68, 26, 11, 61], ⟨146, true, (187769/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (187769/1000000)⟩, ⟨579, true, (18909/200000)⟩, ⟨157, true, (107521/1000000)⟩, ⟨13, true, (183387/500000)⟩, ⟨279, true, (73607/500000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨259, true, (324027/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [48, 60, 69, 27, 16, 18, 54], ⟨467, true, (108393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [49, 61, 70, 28, 11, 8, 54], ⟨569, true, (203609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [50, 62, 71, 29, 31, 6, 35], ⟨679, true, (159009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [46, 23, 72, 74, 31, 66, 65], ⟨246, true, (104767/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [46, 2, 70, 75, 34, 18], ⟨26, true, (100471/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [47, 3, 71, 76, 18, 11], ⟨46, true, (29139/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,1, true⟩, [41, 3, 72, 73, 51, 60, 11], ⟨146, false, (454047/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 9, 28, 68, 72, 66, 65], ⟨347, true, (17533/125000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (17533/125000)⟩, ⟨146, false, (454047/1000000)⟩, ⟨46, true, (29139/250000)⟩, ⟨26, true, (100471/1000000)⟩, ⟨246, true, (104767/500000)⟩, ⟨679, true, (159009/1000000)⟩, ⟨569, true, (203609/1000000)⟩, ⟨467, true, (108393/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 10, 62, 64, 36, 38, 23], ⟨27, true, (114293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [43, 61, 8, 65, 14, 62, 60], ⟨179, true, (111753/1000000)⟩⟩, ⟨.polynomial 30, [1, 80, 71], ⟨25, true, (207293/500000)⟩⟩, ⟨.polynomial 53, [6, 80, 71], ⟨12, true, (286471/1000000)⟩⟩, ⟨.polynomial 54, [7, 78, 35], ⟨29, true, (318323/1000000)⟩⟩, ⟨.polynomial 32, [7, 82, 13], ⟨14, true, (15893/40000)⟩⟩, ⟨.polynomial 33, [85, 80, 12], ⟨59, true, (389609/1000000)⟩⟩, ⟨.polynomial 34, [82, 81, 12], ⟨79, true, (345009/1000000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (345009/1000000)⟩, ⟨59, true, (389609/1000000)⟩, ⟨14, true, (15893/40000)⟩, ⟨29, true, (318323/1000000)⟩, ⟨12, true, (286471/1000000)⟩, ⟨25, true, (207293/500000)⟩, ⟨179, true, (111753/1000000)⟩, ⟨27, true, (114293/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨79, true, (345009/1000000)⟩, ⟨59, true, (389609/1000000)⟩, ⟨14, true, (15893/40000)⟩, ⟨29, true, (318323/1000000)⟩, ⟨12, true, (286471/1000000)⟩, ⟨25, true, (207293/500000)⟩, ⟨179, true, (111753/1000000)⟩, ⟨27, true, (114293/500000)⟩, ⟨347, true, (17533/125000)⟩, ⟨146, false, (454047/1000000)⟩, ⟨246, true, (104767/500000)⟩, ⟨579, true, (18909/200000)⟩, ⟨157, true, (107521/1000000)⟩, ⟨13, true, (183387/500000)⟩, ⟨279, true, (73607/500000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨256, true, (354167/1000000)⟩, ⟨15, true, (183387/500000)⟩, ⟨247, true, (55787/500000)⟩, ⟨127, true, (29627/125000)⟩, ⟨237, true, (96317/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 17, 18, 19, 20, 21, 22, 24, 27, 34, 37, 47, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [45, 20, 12], ⟨125, true, (437537/1000000)⟩⟩, ⟨.polynomial 36, [46, 15, 12], ⟨259, true, (334759/1000000)⟩⟩, ⟨.polynomial 37, [42, 40, 14], ⟨145, true, (293521/1000000)⟩⟩, ⟨.polynomial 38, [61, 5, 7, 60, 33], ⟨24, true, (178777/1000000)⟩⟩, ⟨.polynomial 39, [9, 54, 7, 59, 31], ⟨26, true, (4131/40000)⟩⟩, ⟨.polynomial 2, [63, 51, 9, 54, 39], ⟨123, true, (831/8000)⟩⟩, ⟨.polynomial 41, [24, 51, 60, 5, 39], ⟨157, true, (108407/1000000)⟩⟩, ⟨.polynomial 42, [61, 5, 8, 52, 40], ⟨579, true, (3051/31250)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (3051/31250)⟩, ⟨157, true, (108407/1000000)⟩, ⟨123, true, (831/8000)⟩, ⟨26, true, (4131/40000)⟩, ⟨24, true, (178777/1000000)⟩, ⟨145, true, (293521/1000000)⟩, ⟨259, true, (334759/1000000)⟩, ⟨125, true, (437537/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [54, 43, 52, 23, 17], ⟨129, true, (28029/200000)⟩⟩, ⟨.polynomial 9, [53, 10, 44, 14, 0, 64, 37], ⟨269, true, (33267/250000)⟩⟩, ⟨.polynomial 55, [56, 60, 54, 26, 20, 62, 41], ⟨146, true, (192073/1000000)⟩⟩, ⟨.polynomial 45, [57, 11, 49, 14, 30, 63, 40], ⟨127, true, (123337/500000)⟩⟩, ⟨.polynomial 12, [11, 62, 56, 13, 29, 64, 43], ⟨156, true, (190871/1000000)⟩⟩, ⟨.polynomial 13, [68, 4, 63, 12, 14, 57, 45], ⟨569, true, (5189/25000)⟩⟩, ⟨.polynomial 46, [57, 2, 11, 35, 56, 59, 39], ⟨247, true, (28473/250000)⟩⟩, ⟨.polynomial 16, [32, 53, 51, 61, 60, 4, 39], ⟨267, true, (21461/125000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (21461/125000)⟩, ⟨247, true, (28473/250000)⟩, ⟨569, true, (5189/25000)⟩, ⟨156, true, (190871/1000000)⟩, ⟨127, true, (123337/500000)⟩, ⟨146, true, (192073/1000000)⟩, ⟨269, true, (33267/250000)⟩, ⟨129, true, (28029/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [72, 54, 34, 24, 29, 56, 41], ⟨47, true, (153811/1000000)⟩⟩, ⟨.polynomial 48, [12, 70, 61], ⟨12, true, (11571/40000)⟩⟩, ⟨.polynomial 19, [13, 68, 8], ⟨29, true, (329343/1000000)⟩⟩, ⟨.polynomial 49, [2, 73, 59], ⟨45, true, (339811/1000000)⟩⟩, ⟨.polynomial 22, [75, 73, 7], ⟨15, true, (376871/1000000)⟩⟩, ⟨.polynomial 23, [76, 71, 7], ⟨59, true, (9839/25000)⟩⟩, ⟨.polynomial 25, [67, 10, 15], ⟨125, true, (448081/1000000)⟩⟩, ⟨.polynomial 26, [68, 7, 59], ⟨256, true, (44711/125000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (44711/125000)⟩, ⟨125, true, (448081/1000000)⟩, ⟨59, true, (9839/25000)⟩, ⟨15, true, (376871/1000000)⟩, ⟨45, true, (339811/1000000)⟩, ⟨29, true, (329343/1000000)⟩, ⟨12, true, (11571/40000)⟩, ⟨47, true, (153811/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [69, 38, 16], ⟨259, true, (168923/500000)⟩⟩, ⟨.polynomial 27, [25, 56], ⟨279, true, (37723/250000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (376871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [60, 72, 81, 34, 6, 4], ⟨157, true, (111189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [61, 73, 82, 35, 6, 3], ⟨579, true, (4929/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [61, 73, 82, 24, 7, 4, 66], ⟨569, true, (13127/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [62, 74, 83, 25, 30, 4, 36], ⟨679, true, (170203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 18, 84, 86, 27, 78, 77], ⟨246, true, (105749/500000)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (105749/500000)⟩, ⟨679, true, (170203/1000000)⟩, ⟨569, true, (13127/62500)⟩, ⟨579, true, (4929/50000)⟩, ⟨157, true, (111189/1000000)⟩, ⟨13, true, (376871/1000000)⟩, ⟨279, true, (37723/250000)⟩, ⟨259, true, (168923/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [59, 2, 82, 87, 37, 13], ⟨26, true, (26207/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [60, 3, 83, 88, 13, 49], ⟨46, true, (58817/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 6, 22, 79, 83, 77, 76], ⟨347, true, (28123/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 7, 73, 75, 31, 40, 17], ⟨27, true, (59119/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 8, 74, 76, 85, 59, 30], ⟨237, true, (19297/200000)⟩⟩, ⟨.polynomial 30, [1, 91, 82], ⟨25, true, (105619/250000)⟩⟩, ⟨.polynomial 53, [5, 91, 82], ⟨12, true, (72707/250000)⟩⟩, ⟨.polynomial 54, [6, 89, 29], ⟨29, true, (20681/62500)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (20681/62500)⟩, ⟨12, true, (72707/250000)⟩, ⟨25, true, (105619/250000)⟩, ⟨237, true, (19297/200000)⟩, ⟨27, true, (59119/250000)⟩, ⟨347, true, (28123/200000)⟩, ⟨46, true, (58817/500000)⟩, ⟨26, true, (26207/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (20681/62500)⟩, ⟨12, true, (72707/250000)⟩, ⟨25, true, (105619/250000)⟩, ⟨237, true, (19297/200000)⟩, ⟨27, true, (59119/250000)⟩, ⟨347, true, (28123/200000)⟩, ⟨46, true, (58817/500000)⟩, ⟨246, true, (105749/500000)⟩, ⟨679, true, (170203/1000000)⟩, ⟨569, true, (13127/62500)⟩, ⟨579, true, (4929/50000)⟩, ⟨157, true, (111189/1000000)⟩, ⟨13, true, (376871/1000000)⟩, ⟨279, true, (37723/250000)⟩, ⟨256, true, (44711/125000)⟩, ⟨15, true, (376871/1000000)⟩, ⟨247, true, (28473/250000)⟩, ⟨127, true, (123337/500000)⟩, ⟨146, true, (192073/1000000)⟩, ⟨129, true, (28029/200000)⟩, ⟨179, true, (111753/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 25, 28, 29, 31, 46, 55, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [6, 54, 18], ⟨14, true, (402707/1000000)⟩⟩, ⟨.polynomial 33, [57, 52, 10], ⟨59, true, (6188/15625)⟩⟩, ⟨.polynomial 34, [54, 53, 10], ⟨79, true, (356203/1000000)⟩⟩, ⟨.polynomial 35, [49, 20, 14], ⟨125, true, (450863/1000000)⟩⟩, ⟨.polynomial 36, [50, 17, 14], ⟨259, true, (42809/125000)⟩⟩, ⟨.polynomial 37, [46, 44, 16], ⟨145, true, (297189/1000000)⟩⟩, ⟨.polynomial 38, [65, 5, 7, 64, 37], ⟨24, true, (181403/1000000)⟩⟩, ⟨.polynomial 39, [9, 58, 7, 63, 35], ⟨26, true, (53079/500000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (53079/500000)⟩, ⟨24, true, (181403/1000000)⟩, ⟨145, true, (297189/1000000)⟩, ⟨259, true, (42809/125000)⟩, ⟨125, true, (450863/1000000)⟩, ⟨79, true, (356203/1000000)⟩, ⟨59, true, (6188/15625)⟩, ⟨14, true, (402707/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 2, [67, 55, 9, 58, 43], ⟨123, true, (104463/1000000)⟩⟩, ⟨.polynomial 41, [24, 55, 64, 5, 43], ⟨157, true, (27891/250000)⟩⟩, ⟨.polynomial 42, [65, 5, 8, 56, 44], ⟨579, true, (99537/1000000)⟩⟩, ⟨.polynomial 9, [56, 9, 47, 13, 30, 67, 40], ⟨269, true, (27017/200000)⟩⟩, ⟨.polynomial 55, [59, 63, 57, 34, 19, 65, 44], ⟨146, true, (192391/1000000)⟩⟩, ⟨.polynomial 45, [60, 10, 52, 13, 29, 66, 43], ⟨127, true, (127391/500000)⟩⟩, ⟨.polynomial 12, [10, 65, 59, 12, 28, 67, 46], ⟨156, true, (194631/1000000)⟩⟩, ⟨.polynomial 13, [71, 34, 66, 11, 13, 60, 48], ⟨569, true, (105899/500000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (105899/500000)⟩, ⟨156, true, (194631/1000000)⟩, ⟨127, true, (127391/500000)⟩, ⟨146, true, (192391/1000000)⟩, ⟨269, true, (27017/200000)⟩, ⟨579, true, (99537/1000000)⟩, ⟨157, true, (27891/250000)⟩, ⟨123, true, (104463/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [60, 2, 10, 19, 59, 62, 42], ⟨247, true, (23099/200000)⟩⟩, ⟨.polynomial 16, [31, 56, 54, 64, 63, 4, 42], ⟨267, true, (21541/125000)⟩⟩, ⟨.polynomial 47, [75, 57, 33, 23, 30, 59, 44], ⟨47, true, (156649/1000000)⟩⟩, ⟨.polynomial 48, [11, 73, 64], ⟨12, true, (146079/500000)⟩⟩, ⟨.polynomial 19, [12, 71, 8], ⟨29, true, (334243/1000000)⟩⟩, ⟨.polynomial 49, [2, 76, 62], ⟨45, true, (342649/1000000)⟩⟩, ⟨.polynomial 22, [78, 76, 7], ⟨15, true, (380631/1000000)⟩⟩, ⟨.polynomial 23, [79, 74, 7], ⟨59, true, (198899/500000)⟩⟩]
def state20 : List Endpoint := [⟨59, true, (198899/500000)⟩, ⟨15, true, (380631/1000000)⟩, ⟨45, true, (342649/1000000)⟩, ⟨29, true, (334243/1000000)⟩, ⟨12, true, (146079/500000)⟩, ⟨47, true, (156649/1000000)⟩, ⟨267, true, (21541/125000)⟩, ⟨247, true, (23099/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [70, 10, 14], ⟨125, true, (229673/500000)⟩⟩, ⟨.polynomial 26, [71, 7, 62], ⟨256, true, (44791/125000)⟩⟩, ⟨.polynomial 50, [72, 39, 15], ⟨259, true, (343429/1000000)⟩⟩, ⟨.polynomial 27, [24, 59], ⟨279, true, (38947/250000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (380631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [63, 75, 84, 33, 6, 4], ⟨157, true, (56607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [64, 76, 85, 34, 6, 3], ⟨579, true, (1561/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [64, 76, 85, 23, 7, 4, 69], ⟨569, true, (10607/50000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (10607/50000)⟩, ⟨579, true, (1561/15625)⟩, ⟨157, true, (56607/500000)⟩, ⟨13, true, (380631/1000000)⟩, ⟨279, true, (38947/250000)⟩, ⟨259, true, (343429/1000000)⟩, ⟨256, true, (44791/125000)⟩, ⟨125, true, (229673/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [65, 77, 86, 24, 29, 4, 52], ⟨679, true, (34731/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [62, 18, 87, 89, 26, 81, 80], ⟨246, true, (26547/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [62, 2, 85, 90, 36, 13], ⟨26, true, (10663/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [63, 3, 86, 91, 13, 57], ⟨46, true, (59017/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 6, 22, 82, 86, 80, 79], ⟨347, true, (14091/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 7, 76, 78, 30, 39, 17], ⟨27, true, (120011/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 8, 77, 79, 88, 62, 29], ⟨237, true, (96583/1000000)⟩⟩, ⟨.polynomial 30, [1, 94, 85], ⟨25, true, (213011/500000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (213011/500000)⟩, ⟨237, true, (96583/1000000)⟩, ⟨27, true, (120011/500000)⟩, ⟨347, true, (14091/100000)⟩, ⟨46, true, (59017/500000)⟩, ⟨26, true, (10663/100000)⟩, ⟨246, true, (26547/125000)⟩, ⟨679, true, (34731/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨25, true, (213011/500000)⟩, ⟨237, true, (96583/1000000)⟩, ⟨27, true, (120011/500000)⟩, ⟨347, true, (14091/100000)⟩, ⟨46, true, (59017/500000)⟩, ⟨26, true, (10663/100000)⟩, ⟨246, true, (26547/125000)⟩, ⟨679, true, (34731/200000)⟩, ⟨569, true, (10607/50000)⟩, ⟨579, true, (1561/15625)⟩, ⟨157, true, (56607/500000)⟩, ⟨13, true, (380631/1000000)⟩, ⟨279, true, (38947/250000)⟩, ⟨256, true, (44791/125000)⟩, ⟨15, true, (380631/1000000)⟩, ⟨247, true, (23099/200000)⟩, ⟨127, true, (127391/500000)⟩, ⟨146, true, (192391/1000000)⟩, ⟨269, true, (27017/200000)⟩, ⟨129, true, (28029/200000)⟩, ⟨179, true, (111753/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 23, 26, 27, 28, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [5, 54, 45], ⟨12, true, (29263/100000)⟩⟩, ⟨.polynomial 54, [6, 52, 19], ⟨29, true, (66943/200000)⟩⟩, ⟨.polynomial 32, [6, 56, 19], ⟨14, true, (16137/40000)⟩⟩, ⟨.polynomial 33, [59, 54, 11], ⟨59, true, (19907/50000)⟩⟩, ⟨.polynomial 34, [56, 55, 11], ⟨79, true, (71931/200000)⟩⟩, ⟨.polynomial 35, [51, 21, 15], ⟨125, true, (115249/250000)⟩⟩, ⟨.polynomial 36, [52, 18, 15], ⟨259, true, (87173/250000)⟩⟩, ⟨.polynomial 37, [48, 46, 17], ⟨145, true, (149607/500000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (149607/500000)⟩, ⟨259, true, (87173/250000)⟩, ⟨125, true, (115249/250000)⟩, ⟨79, true, (71931/200000)⟩, ⟨59, true, (19907/50000)⟩, ⟨14, true, (16137/40000)⟩, ⟨29, true, (66943/200000)⟩, ⟨12, true, (29263/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [67, 5, 7, 66, 39], ⟨24, true, (45569/250000)⟩⟩, ⟨.polynomial 39, [9, 60, 7, 65, 37], ⟨26, true, (26799/250000)⟩⟩, ⟨.polynomial 56, [69, 4, 9, 34, 44], ⟨123, true, (52917/500000)⟩⟩, ⟨.polynomial 41, [25, 57, 66, 5, 45], ⟨157, true, (28359/250000)⟩⟩, ⟨.polynomial 42, [67, 5, 8, 58, 46], ⟨579, true, (100659/1000000)⟩⟩, ⟨.polynomial 9, [58, 9, 49, 13, 32, 69, 42], ⟨269, true, (135881/1000000)⟩⟩, ⟨.polynomial 55, [61, 65, 59, 36, 20, 67, 46], ⟨146, true, (192533/1000000)⟩⟩, ⟨.polynomial 45, [62, 10, 54, 13, 30, 68, 45], ⟨127, true, (128687/500000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (128687/500000)⟩, ⟨146, true, (192533/1000000)⟩, ⟨269, true, (135881/1000000)⟩, ⟨579, true, (100659/1000000)⟩, ⟨157, true, (28359/250000)⟩, ⟨123, true, (52917/500000)⟩, ⟨26, true, (26799/250000)⟩, ⟨24, true, (45569/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [10, 67, 61, 12, 29, 69, 48], ⟨156, true, (24589/125000)⟩⟩, ⟨.polynomial 13, [73, 36, 68, 11, 13, 62, 50], ⟨569, true, (8577/40000)⟩⟩, ⟨.polynomial 46, [62, 2, 10, 19, 61, 64, 44], ⟨247, true, (29029/250000)⟩⟩, ⟨.polynomial 16, [32, 58, 56, 66, 65, 4, 44], ⟨267, true, (86229/500000)⟩⟩, ⟨.polynomial 47, [77, 59, 34, 23, 31, 61, 46], ⟨47, true, (157779/1000000)⟩⟩, ⟨.polynomial 48, [11, 75, 66], ⟨12, true, (73299/250000)⟩⟩, ⟨.polynomial 19, [12, 73, 8], ⟨29, true, (336077/1000000)⟩⟩, ⟨.polynomial 49, [2, 78, 64], ⟨45, true, (343779/1000000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (343779/1000000)⟩, ⟨29, true, (336077/1000000)⟩, ⟨12, true, (73299/250000)⟩, ⟨47, true, (157779/1000000)⟩, ⟨267, true, (86229/500000)⟩, ⟨247, true, (29029/250000)⟩, ⟨569, true, (8577/40000)⟩, ⟨156, true, (24589/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [80, 78, 7], ⟨15, true, (47839/125000)⟩⟩, ⟨.polynomial 23, [81, 76, 7], ⟨59, true, (16017/40000)⟩⟩, ⟨.polynomial 25, [72, 10, 14], ⟨125, true, (46381/100000)⟩⟩, ⟨.polynomial 26, [73, 7, 64], ⟨256, true, (179229/500000)⟩⟩, ⟨.polynomial 50, [74, 40, 15], ⟨259, true, (349447/1000000)⟩⟩, ⟨.polynomial 27, [24, 61], ⟨279, true, (78649/500000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (47839/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [65, 77, 86, 33, 6, 4], ⟨157, true, (7131/62500)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (7131/62500)⟩, ⟨13, true, (47839/125000)⟩, ⟨279, true, (78649/500000)⟩, ⟨259, true, (349447/1000000)⟩, ⟨256, true, (179229/500000)⟩, ⟨125, true, (46381/100000)⟩, ⟨59, true, (16017/40000)⟩, ⟨15, true, (47839/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [66, 78, 87, 34, 6, 3], ⟨579, true, (101069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [66, 78, 87, 23, 28, 3, 53], ⟨679, true, (546/3125)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 17, 88, 90, 25, 82, 81], ⟨246, true, (106351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [63, 17, 86, 91, 35, 12], ⟨26, true, (26847/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [64, 18, 87, 92, 12, 58], ⟨46, true, (118193/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 5, 21, 83, 87, 81, 80], ⟨347, true, (35251/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 6, 77, 79, 29, 38, 16], ⟨27, true, (30171/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 7, 78, 80, 89, 63, 28], ⟨237, true, (96811/1000000)⟩⟩]
def state27 : List Endpoint := [⟨237, true, (96811/1000000)⟩, ⟨27, true, (30171/125000)⟩, ⟨347, true, (35251/250000)⟩, ⟨46, true, (118193/1000000)⟩, ⟨26, true, (26847/250000)⟩, ⟨246, true, (106351/500000)⟩, ⟨679, true, (546/3125)⟩, ⟨579, true, (101069/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨237, true, (96811/1000000)⟩, ⟨27, true, (30171/125000)⟩, ⟨347, true, (35251/250000)⟩, ⟨46, true, (118193/1000000)⟩, ⟨26, true, (26847/250000)⟩, ⟨246, true, (106351/500000)⟩, ⟨679, true, (546/3125)⟩, ⟨579, true, (101069/1000000)⟩, ⟨157, true, (7131/62500)⟩, ⟨13, true, (47839/125000)⟩, ⟨279, true, (78649/500000)⟩, ⟨256, true, (179229/500000)⟩, ⟨59, true, (16017/40000)⟩, ⟨15, true, (47839/125000)⟩, ⟨247, true, (29029/250000)⟩, ⟨127, true, (128687/500000)⟩, ⟨146, true, (192533/1000000)⟩, ⟨269, true, (135881/1000000)⟩, ⟨129, true, (28029/200000)⟩, ⟨179, true, (111753/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 21, 24, 25, 26, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [1, 54, 45], ⟨25, true, (53421/125000)⟩⟩, ⟨.polynomial 53, [5, 54, 45], ⟨12, true, (73347/250000)⟩⟩, ⟨.polynomial 54, [6, 52, 19], ⟨29, true, (336269/1000000)⟩⟩, ⟨.polynomial 32, [6, 56, 19], ⟨14, true, (201863/500000)⟩⟩, ⟨.polynomial 34, [55, 54, 10], ⟨79, true, (4509/12500)⟩⟩, ⟨.polynomial 35, [50, 20, 13], ⟨125, true, (46447/100000)⟩⟩, ⟨.polynomial 36, [51, 16, 13], ⟨259, true, (351367/1000000)⟩⟩, ⟨.polynomial 37, [47, 45, 15], ⟨145, true, (4689/15625)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (4689/15625)⟩, ⟨259, true, (351367/1000000)⟩, ⟨125, true, (46447/100000)⟩, ⟨79, true, (4509/12500)⟩, ⟨14, true, (201863/500000)⟩, ⟨29, true, (336269/1000000)⟩, ⟨12, true, (73347/250000)⟩, ⟨25, true, (53421/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [66, 4, 6, 65, 38], ⟨24, true, (45661/250000)⟩⟩, ⟨.polynomial 39, [8, 59, 6, 64, 36], ⟨26, true, (21521/200000)⟩⟩, ⟨.polynomial 56, [68, 4, 8, 33, 43], ⟨123, true, (6651/62500)⟩⟩, ⟨.polynomial 41, [24, 56, 65, 5, 44], ⟨157, true, (22837/200000)⟩⟩, ⟨.polynomial 42, [66, 5, 24, 57, 45], ⟨579, true, (6333/62500)⟩⟩, ⟨.polynomial 9, [57, 25, 48, 12, 31, 68, 41], ⟨269, true, (136393/1000000)⟩⟩, ⟨.polynomial 55, [60, 64, 58, 35, 19, 66, 45], ⟨146, true, (38517/200000)⟩⟩, ⟨.polynomial 45, [61, 10, 53, 12, 29, 67, 44], ⟨127, true, (25823/100000)⟩⟩]
def state29 : List Endpoint := [⟨127, true, (25823/100000)⟩, ⟨146, true, (38517/200000)⟩, ⟨269, true, (136393/1000000)⟩, ⟨579, true, (6333/62500)⟩, ⟨157, true, (22837/200000)⟩, ⟨123, true, (6651/62500)⟩, ⟨26, true, (21521/200000)⟩, ⟨24, true, (45661/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [10, 66, 60, 28, 27, 68, 47], ⟨156, true, (6177/31250)⟩⟩, ⟨.polynomial 13, [72, 35, 67, 11, 29, 61, 49], ⟨569, true, (10783/50000)⟩⟩, ⟨.polynomial 46, [61, 2, 10, 18, 60, 63, 43], ⟨247, true, (29103/250000)⟩⟩, ⟨.polynomial 16, [30, 57, 55, 65, 64, 4, 43], ⟨267, true, (21561/125000)⟩⟩, ⟨.polynomial 47, [76, 58, 33, 22, 29, 60, 45], ⟨47, true, (1267/8000)⟩⟩, ⟨.polynomial 48, [11, 74, 65], ⟨12, true, (58721/200000)⟩⟩, ⟨.polynomial 19, [12, 72, 8], ⟨29, true, (168499/500000)⟩⟩, ⟨.polynomial 49, [2, 77, 63], ⟨45, true, (551/1600)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (551/1600)⟩, ⟨29, true, (168499/500000)⟩, ⟨12, true, (58721/200000)⟩, ⟨47, true, (1267/8000)⟩, ⟨267, true, (21561/125000)⟩, ⟨247, true, (29103/250000)⟩, ⟨569, true, (10783/50000)⟩, ⟨156, true, (6177/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [53, 36, 46], ⟨45, false, (137581/200000)⟩⟩, ⟨.polynomial 57, [1, 37, 47], ⟨49, true, (2479/5000)⟩⟩, ⟨.polynomial 22, [81, 79, 9], ⟨15, true, (23979/62500)⟩⟩, ⟨.polynomial 23, [82, 77, 9], ⟨59, true, (20083/50000)⟩⟩, ⟨.polynomial 25, [73, 12, 16], ⟨125, true, (93083/200000)⟩⟩, ⟨.polynomial 26, [74, 9, 65], ⟨256, true, (44811/125000)⟩⟩, ⟨.polynomial 50, [75, 40, 17], ⟨259, true, (175813/500000)⟩⟩, ⟨.polynomial 27, [26, 62], ⟨279, true, (39441/250000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (39441/250000)⟩, ⟨259, true, (175813/500000)⟩, ⟨256, true, (44811/125000)⟩, ⟨125, true, (93083/200000)⟩, ⟨59, true, (20083/50000)⟩, ⟨15, true, (23979/62500)⟩, ⟨49, true, (2479/5000)⟩, ⟨45, false, (137581/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [5], ⟨13, true, (23979/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [66, 78, 87, 34, 6, 4], ⟨157, true, (114441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [67, 79, 88, 35, 6, 3], ⟨579, true, (101529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [67, 79, 88, 25, 14, 16, 73], ⟨467, true, (112051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [68, 80, 89, 26, 31, 4, 55], ⟨679, true, (175049/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 20, 90, 92, 28, 84, 83], ⟨246, true, (212843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [65, 20, 88, 93, 37, 15], ⟨26, true, (107707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [66, 21, 89, 94, 15, 13], ⟨46, true, (11839/100000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (11839/100000)⟩, ⟨26, true, (107707/1000000)⟩, ⟨246, true, (212843/1000000)⟩, ⟨679, true, (175049/1000000)⟩, ⟨467, true, (112051/1000000)⟩, ⟨579, true, (101529/1000000)⟩, ⟨157, true, (114441/1000000)⟩, ⟨13, true, (23979/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨46, true, (11839/100000)⟩, ⟨26, true, (107707/1000000)⟩, ⟨246, true, (212843/1000000)⟩, ⟨679, true, (175049/1000000)⟩, ⟨467, true, (112051/1000000)⟩, ⟨579, true, (101529/1000000)⟩, ⟨157, true, (114441/1000000)⟩, ⟨13, true, (23979/62500)⟩, ⟨279, true, (39441/250000)⟩, ⟨256, true, (44811/125000)⟩, ⟨59, true, (20083/50000)⟩, ⟨15, true, (23979/62500)⟩, ⟨49, true, (2479/5000)⟩, ⟨45, false, (137581/200000)⟩, ⟨12, true, (58721/200000)⟩, ⟨247, true, (29103/250000)⟩, ⟨569, true, (10783/50000)⟩, ⟨127, true, (25823/100000)⟩, ⟨146, true, (38517/200000)⟩, ⟨269, true, (136393/1000000)⟩, ⟨123, true, (6651/62500)⟩, ⟨24, true, (45661/250000)⟩, ⟨25, true, (53421/125000)⟩, ⟨129, true, (28029/200000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 18, 21, 22, 24, 25, 26, 29, 31, 39, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [30, 16, 53, 58, 13, 25], ⟨456, false, (4233/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 7, 18, 49, 53, 47, 46], ⟨347, true, (28207/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [29, 8, 43, 45, 23, 24, 16], ⟨27, true, (48381/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 9, 44, 46, 55, 29, 23], ⟨237, true, (24227/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 43, 8, 47, 28, 44, 42], ⟨179, true, (55903/500000)⟩⟩, ⟨.polynomial 30, [2, 62, 53], ⟨25, true, (85581/200000)⟩⟩, ⟨.polynomial 53, [7, 62, 53], ⟨12, true, (293707/1000000)⟩⟩, ⟨.polynomial 54, [8, 60, 26], ⟨29, true, (3371/10000)⟩⟩]
def state33 : List Endpoint := [⟨29, true, (3371/10000)⟩, ⟨12, true, (293707/1000000)⟩, ⟨25, true, (85581/200000)⟩, ⟨179, true, (55903/500000)⟩, ⟨237, true, (24227/250000)⟩, ⟨27, true, (48381/200000)⟩, ⟨347, true, (28207/200000)⟩, ⟨456, false, (4233/8000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [8, 64, 26], ⟨14, true, (16159/40000)⟩⟩, ⟨.polynomial 34, [63, 62, 12], ⟨79, true, (361049/1000000)⟩⟩, ⟨.polynomial 35, [58, 27, 16], ⟨125, true, (465671/1000000)⟩⟩, ⟨.polynomial 36, [59, 19, 16], ⟨259, true, (352293/1000000)⟩⟩, ⟨.polynomial 37, [55, 53, 18], ⟨145, true, (300441/1000000)⟩⟩, ⟨.polynomial 38, [74, 4, 6, 73, 46], ⟨24, true, (36563/200000)⟩⟩, ⟨.polynomial 39, [8, 67, 6, 72, 44], ⟨26, true, (107797/1000000)⟩⟩, ⟨.polynomial 56, [76, 4, 8, 41, 51], ⟨123, true, (853/8000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (853/8000)⟩, ⟨26, true, (107797/1000000)⟩, ⟨24, true, (36563/200000)⟩, ⟨145, true, (300441/1000000)⟩, ⟨259, true, (352293/1000000)⟩, ⟨125, true, (465671/1000000)⟩, ⟨79, true, (361049/1000000)⟩, ⟨14, true, (16159/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [27, 64, 73, 5, 52], ⟨157, true, (4579/40000)⟩⟩, ⟨.polynomial 42, [74, 5, 27, 65, 53], ⟨579, true, (101619/1000000)⟩⟩, ⟨.polynomial 9, [65, 28, 56, 12, 41, 76, 49], ⟨269, true, (136643/1000000)⟩⟩, ⟨.polynomial 55, [68, 72, 66, 31, 21, 74, 53], ⟨146, true, (192737/1000000)⟩⟩, ⟨.polynomial 45, [69, 10, 61, 12, 35, 75, 52], ⟨127, true, (16159/62500)⟩⟩, ⟨.polynomial 12, [10, 74, 68, 31, 30, 76, 55], ⟨156, true, (99031/500000)⟩⟩, ⟨.polynomial 13, [80, 45, 75, 11, 32, 69, 57], ⟨569, true, (216183/1000000)⟩⟩, ⟨.polynomial 46, [69, 2, 10, 19, 68, 71, 51], ⟨247, true, (7283/62500)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (7283/62500)⟩, ⟨569, true, (216183/1000000)⟩, ⟨156, true, (99031/500000)⟩, ⟨127, true, (16159/62500)⟩, ⟨146, true, (192737/1000000)⟩, ⟨269, true, (136643/1000000)⟩, ⟨579, true, (101619/1000000)⟩, ⟨157, true, (4579/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [33, 65, 63, 73, 72, 4, 51], ⟨267, true, (172519/1000000)⟩⟩, ⟨.polynomial 47, [84, 66, 36, 23, 32, 68, 53], ⟨47, true, (158643/1000000)⟩⟩, ⟨.polynomial 48, [11, 82, 73], ⟨12, true, (293797/1000000)⟩⟩, ⟨.polynomial 19, [12, 80, 8], ⟨29, true, (2109/6250)⟩⟩, ⟨.polynomial 49, [2, 85, 71], ⟨45, true, (344643/1000000)⟩⟩, ⟨.polynomial 57, [61, 39, 54], ⟨45, false, (68667/100000)⟩⟩, ⟨.polynomial 57, [1, 40, 55], ⟨49, true, (497303/1000000)⟩⟩, ⟨.polynomial 22, [89, 87, 9], ⟨15, true, (192031/500000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (192031/500000)⟩, ⟨49, true, (497303/1000000)⟩, ⟨45, false, (68667/100000)⟩, ⟨45, true, (344643/1000000)⟩, ⟨29, true, (2109/6250)⟩, ⟨12, true, (293797/1000000)⟩, ⟨47, true, (158643/1000000)⟩, ⟨267, true, (172519/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 23, [90, 85, 9], ⟨59, true, (402183/1000000)⟩⟩, ⟨.polynomial 25, [81, 12, 16], ⟨125, true, (466019/1000000)⟩⟩, ⟨.polynomial 26, [82, 9, 73], ⟨256, true, (358519/1000000)⟩⟩, ⟨.polynomial 50, [83, 43, 17], ⟨259, true, (352383/1000000)⟩⟩, ⟨.polynomial 27, [26, 70], ⟨279, true, (39477/250000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (192031/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [74, 86, 95, 35, 6, 4], ⟨157, true, (7161/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [75, 87, 96, 36, 6, 3], ⟨579, true, (50851/500000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (50851/500000)⟩, ⟨157, true, (7161/62500)⟩, ⟨13, true, (192031/500000)⟩, ⟨279, true, (39477/250000)⟩, ⟨259, true, (352383/1000000)⟩, ⟨256, true, (358519/1000000)⟩, ⟨125, true, (466019/1000000)⟩, ⟨59, true, (402183/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨579, true, (50851/500000)⟩, ⟨157, true, (7161/62500)⟩, ⟨13, true, (192031/500000)⟩, ⟨279, true, (39477/250000)⟩, ⟨256, true, (358519/1000000)⟩, ⟨59, true, (402183/1000000)⟩, ⟨15, true, (192031/500000)⟩, ⟨49, true, (497303/1000000)⟩, ⟨45, false, (68667/100000)⟩, ⟨45, true, (344643/1000000)⟩, ⟨29, true, (2109/6250)⟩, ⟨12, true, (293797/1000000)⟩, ⟨47, true, (158643/1000000)⟩, ⟨247, true, (7283/62500)⟩, ⟨569, true, (216183/1000000)⟩, ⟨156, true, (99031/500000)⟩, ⟨127, true, (16159/62500)⟩, ⟨146, true, (192737/1000000)⟩, ⟨269, true, (136643/1000000)⟩, ⟨123, true, (853/8000)⟩, ⟨26, true, (107797/1000000)⟩, ⟨24, true, (36563/200000)⟩, ⟨79, true, (361049/1000000)⟩, ⟨25, true, (85581/200000)⟩, ⟨179, true, (55903/500000)⟩, ⟨129, true, (28029/200000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 30, 34, 35, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [37, 49, 58, 20, 12, 13, 43], ⟨467, true, (56067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [38, 50, 59, 21, 23, 4, 25], ⟨679, true, (8759/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [35, 17, 60, 62, 23, 54, 53], ⟨246, true, (53227/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [35, 17, 58, 63, 26, 13], ⟨26, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [36, 18, 59, 64, 13, 11], ⟨46, true, (118639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [37, 19, 60, 65, 13, 32], ⟨456, false, (264119/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 7, 22, 56, 60, 54, 53], ⟨347, true, (141047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 8, 50, 52, 28, 30, 18], ⟨27, true, (242141/1000000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (242141/1000000)⟩, ⟨347, true, (141047/1000000)⟩, ⟨456, false, (264119/500000)⟩, ⟨46, true, (118639/1000000)⟩, ⟨26, true, (21569/200000)⟩, ⟨246, true, (53227/250000)⟩, ⟨679, true, (8759/50000)⟩, ⟨467, true, (56067/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 9, 51, 53, 62, 36, 27], ⟨237, true, (96943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 50, 8, 54, 35, 51, 49], ⟨179, true, (55919/500000)⟩⟩, ⟨.polynomial 30, [2, 69, 60], ⟨25, true, (428141/1000000)⟩⟩, ⟨.polynomial 53, [7, 69, 60], ⟨12, true, (58769/200000)⟩⟩, ⟨.polynomial 54, [8, 67, 30], ⟨29, true, (21093/62500)⟩⟩, ⟨.polynomial 32, [8, 71, 30], ⟨14, true, (50547/125000)⟩⟩, ⟨.polynomial 34, [70, 69, 12], ⟨79, true, (18059/50000)⟩⟩, ⟨.polynomial 35, [65, 31, 16], ⟨125, true, (11653/25000)⟩⟩]
def state39 : List Endpoint := [⟨125, true, (11653/25000)⟩, ⟨79, true, (18059/50000)⟩, ⟨14, true, (50547/125000)⟩, ⟨29, true, (21093/62500)⟩, ⟨12, true, (58769/200000)⟩, ⟨25, true, (428141/1000000)⟩, ⟨179, true, (55919/500000)⟩, ⟨237, true, (96943/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [66, 19, 16], ⟨259, true, (35261/100000)⟩⟩, ⟨.polynomial 37, [62, 60, 18], ⟨145, true, (9393/31250)⟩⟩, ⟨.polynomial 38, [81, 4, 6, 80, 53], ⟨24, true, (182931/1000000)⟩⟩, ⟨.polynomial 39, [8, 74, 6, 79, 51], ⟨26, true, (21577/200000)⟩⟩, ⟨.polynomial 56, [83, 4, 8, 48, 58], ⟨123, true, (106707/1000000)⟩⟩, ⟨.polynomial 41, [27, 71, 80, 5, 59], ⟨157, true, (114589/1000000)⟩⟩, ⟨.polynomial 42, [81, 5, 27, 72, 60], ⟨579, true, (25433/250000)⟩⟩, ⟨.polynomial 9, [72, 28, 63, 12, 48, 83, 56], ⟨269, true, (547/4000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (547/4000)⟩, ⟨579, true, (25433/250000)⟩, ⟨157, true, (114589/1000000)⟩, ⟨123, true, (106707/1000000)⟩, ⟨26, true, (21577/200000)⟩, ⟨24, true, (182931/1000000)⟩, ⟨145, true, (9393/31250)⟩, ⟨259, true, (35261/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [75, 79, 73, 31, 21, 81, 60], ⟨146, true, (192991/1000000)⟩⟩, ⟨.polynomial 45, [76, 10, 68, 12, 38, 82, 59], ⟨127, true, (64669/250000)⟩⟩, ⟨.polynomial 12, [10, 81, 75, 31, 30, 83, 62], ⟨156, true, (12389/62500)⟩⟩, ⟨.polynomial 13, [87, 52, 82, 11, 32, 76, 64], ⟨569, true, (27049/125000)⟩⟩, ⟨.polynomial 46, [76, 2, 10, 19, 75, 78, 58], ⟨247, true, (116573/1000000)⟩⟩, ⟨.polynomial 16, [33, 72, 70, 80, 79, 4, 58], ⟨267, true, (86283/500000)⟩⟩, ⟨.polynomial 47, [91, 73, 36, 23, 32, 75, 60], ⟨47, true, (31751/200000)⟩⟩, ⟨.polynomial 48, [11, 89, 80], ⟨12, true, (58777/200000)⟩⟩]
def state41 : List Endpoint := [⟨12, true, (58777/200000)⟩, ⟨47, true, (31751/200000)⟩, ⟨267, true, (86283/500000)⟩, ⟨247, true, (116573/1000000)⟩, ⟨569, true, (27049/125000)⟩, ⟨156, true, (12389/62500)⟩, ⟨127, true, (64669/250000)⟩, ⟨146, true, (192991/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨12, true, (58777/200000)⟩, ⟨47, true, (31751/200000)⟩, ⟨267, true, (86283/500000)⟩, ⟨247, true, (116573/1000000)⟩, ⟨569, true, (27049/125000)⟩, ⟨156, true, (12389/62500)⟩, ⟨127, true, (64669/250000)⟩, ⟨146, true, (192991/1000000)⟩, ⟨269, true, (547/4000)⟩, ⟨579, true, (25433/250000)⟩, ⟨157, true, (114589/1000000)⟩, ⟨123, true, (106707/1000000)⟩, ⟨26, true, (21577/200000)⟩, ⟨24, true, (182931/1000000)⟩, ⟨79, true, (18059/50000)⟩, ⟨25, true, (428141/1000000)⟩, ⟨179, true, (55919/500000)⟩, ⟨27, true, (242141/1000000)⟩, ⟨279, true, (39477/250000)⟩, ⟨59, true, (402183/1000000)⟩, ⟨129, true, (28029/200000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 21, 22, 24, 35, 37, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [12, 50, 8], ⟨29, true, (67527/200000)⟩⟩, ⟨.polynomial 49, [2, 55, 41], ⟨45, true, (68951/200000)⟩⟩, ⟨.polynomial 57, [31, 21, 24], ⟨45, false, (686147/1000000)⟩⟩, ⟨.polynomial 57, [1, 22, 25], ⟨49, true, (248969/500000)⟩⟩, ⟨.polynomial 22, [59, 57, 9], ⟨15, true, (12007/31250)⟩⟩, ⟨.polynomial 23, [60, 55, 9], ⟨59, true, (50299/125000)⟩⟩, ⟨.polynomial 25, [51, 12, 16], ⟨125, true, (93253/200000)⟩⟩, ⟨.polynomial 26, [52, 9, 43], ⟨256, true, (179283/500000)⟩⟩]
def state42 : List Endpoint := [⟨256, true, (179283/500000)⟩, ⟨125, true, (93253/200000)⟩, ⟨59, true, (50299/125000)⟩, ⟨15, true, (12007/31250)⟩, ⟨49, true, (248969/500000)⟩, ⟨45, false, (686147/1000000)⟩, ⟨45, true, (68951/200000)⟩, ⟨29, true, (67527/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [53, 26, 17], ⟨259, true, (1102/3125)⟩⟩, ⟨.polynomial 27, [23, 40], ⟨279, true, (31593/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [43, 55, 64, 27, 5, 3], ⟨157, true, (114631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [44, 56, 65, 28, 5, 2], ⟨579, true, (20353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [44, 56, 65, 24, 13, 15, 50], ⟨467, true, (112167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [45, 57, 66, 25, 27, 3, 29], ⟨679, true, (175239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [42, 19, 67, 69, 27, 61, 60], ⟨246, true, (53237/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [42, 19, 65, 70, 30, 14], ⟨26, true, (53953/500000)⟩⟩]
def state43 : List Endpoint := [⟨26, true, (53953/500000)⟩, ⟨246, true, (53237/250000)⟩, ⟨679, true, (175239/1000000)⟩, ⟨467, true, (112167/1000000)⟩, ⟨579, true, (20353/200000)⟩, ⟨157, true, (114631/1000000)⟩, ⟨279, true, (31593/200000)⟩, ⟨259, true, (1102/3125)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [43, 20, 66, 71, 14, 12], ⟨46, true, (14843/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [44, 21, 67, 72, 14, 39], ⟨456, false, (527863/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [42, 7, 56, 58, 31, 33, 18], ⟨27, true, (7571/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 8, 57, 59, 68, 42, 30], ⟨237, true, (96957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [2, 56, 7, 60, 41, 57, 55], ⟨179, true, (111851/1000000)⟩⟩, ⟨.polynomial 30, [2, 75, 66], ⟨25, true, (26767/62500)⟩⟩, ⟨.polynomial 53, [6, 75, 66], ⟨12, true, (146953/500000)⟩⟩, ⟨.polynomial 54, [7, 73, 31], ⟨29, true, (42207/125000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (42207/125000)⟩, ⟨12, true, (146953/500000)⟩, ⟨25, true, (26767/62500)⟩, ⟨179, true, (111851/1000000)⟩, ⟨237, true, (96957/1000000)⟩, ⟨27, true, (7571/31250)⟩, ⟨456, false, (527863/1000000)⟩, ⟨46, true, (14843/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [7, 77, 31], ⟨14, true, (80947/200000)⟩⟩, ⟨.polynomial 34, [76, 75, 11], ⟨79, true, (361239/1000000)⟩⟩, ⟨.polynomial 35, [71, 32, 15], ⟨125, true, (466307/1000000)⟩⟩, ⟨.polynomial 36, [72, 17, 15], ⟨259, true, (35273/100000)⟩⟩, ⟨.polynomial 37, [68, 66, 17], ⟨145, true, (300631/1000000)⟩⟩, ⟨.polynomial 38, [87, 4, 6, 86, 59], ⟨24, true, (5719/31250)⟩⟩, ⟨.polynomial 39, [8, 80, 6, 85, 57], ⟨26, true, (107927/1000000)⟩⟩, ⟨.polynomial 56, [89, 4, 8, 54, 64], ⟨123, true, (106741/1000000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (106741/1000000)⟩, ⟨26, true, (107927/1000000)⟩, ⟨24, true, (5719/31250)⟩, ⟨145, true, (300631/1000000)⟩, ⟨259, true, (35273/100000)⟩, ⟨125, true, (466307/1000000)⟩, ⟨79, true, (361239/1000000)⟩, ⟨14, true, (80947/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨123, true, (106741/1000000)⟩, ⟨26, true, (107927/1000000)⟩, ⟨24, true, (5719/31250)⟩, ⟨145, true, (300631/1000000)⟩, ⟨259, true, (35273/100000)⟩, ⟨125, true, (466307/1000000)⟩, ⟨79, true, (361239/1000000)⟩, ⟨29, true, (42207/125000)⟩, ⟨25, true, (26767/62500)⟩, ⟨179, true, (111851/1000000)⟩, ⟨237, true, (96957/1000000)⟩, ⟨27, true, (7571/31250)⟩, ⟨246, true, (53237/250000)⟩, ⟨279, true, (31593/200000)⟩, ⟨256, true, (179283/500000)⟩, ⟨59, true, (50299/125000)⟩, ⟨15, true, (12007/31250)⟩, ⟨49, true, (248969/500000)⟩, ⟨247, true, (116573/1000000)⟩, ⟨129, true, (28029/200000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 22, 24, 26, 27, 28, 35, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 41, [16, 43, 51, 5, 31], ⟨157, true, (28659/250000)⟩⟩, ⟨.polynomial 42, [52, 5, 16, 44, 32], ⟨579, true, (101777/1000000)⟩⟩, ⟨.polynomial 9, [44, 17, 35, 10, 21, 54, 29], ⟨269, true, (136797/1000000)⟩⟩, ⟨.polynomial 55, [47, 50, 45, 20, 15, 52, 32], ⟨146, true, (1931/10000)⟩⟩, ⟨.polynomial 45, [48, 10, 40, 11, 22, 53, 32], ⟨127, true, (258733/1000000)⟩⟩, ⟨.polynomial 12, [10, 52, 47, 20, 19, 54, 34], ⟨156, true, (24787/125000)⟩⟩, ⟨.polynomial 13, [58, 25, 53, 11, 21, 48, 36], ⟨569, true, (216477/1000000)⟩⟩, ⟨.polynomial 46, [48, 2, 10, 17, 47, 50, 31], ⟨247, true, (7287/62500)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (7287/62500)⟩, ⟨569, true, (216477/1000000)⟩, ⟨156, true, (24787/125000)⟩, ⟨127, true, (258733/1000000)⟩, ⟨146, true, (1931/10000)⟩, ⟨269, true, (136797/1000000)⟩, ⟨579, true, (101777/1000000)⟩, ⟨157, true, (28659/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [22, 44, 42, 52, 51, 4, 31], ⟨267, true, (10787/62500)⟩⟩, ⟨.polynomial 48, [10, 59, 51], ⟨12, true, (293927/1000000)⟩⟩, ⟨.polynomial 19, [11, 57, 7], ⟨29, true, (84431/250000)⟩⟩, ⟨.polynomial 22, [63, 61, 5], ⟨15, true, (48037/125000)⟩⟩, ⟨.polynomial 23, [64, 59, 5], ⟨59, true, (402477/1000000)⟩⟩, ⟨.polynomial 25, [56, 8, 12], ⟨125, true, (466369/1000000)⟩⟩, ⟨.polynomial 26, [57, 5, 48], ⟨256, true, (5603/15625)⟩⟩, ⟨.polynomial 50, [58, 28, 13], ⟨259, true, (176371/500000)⟩⟩]
def state47 : List Endpoint := [⟨259, true, (176371/500000)⟩, ⟨256, true, (5603/15625)⟩, ⟨125, true, (466369/1000000)⟩, ⟨59, true, (402477/1000000)⟩, ⟨15, true, (48037/125000)⟩, ⟨29, true, (84431/250000)⟩, ⟨12, true, (293927/1000000)⟩, ⟨267, true, (10787/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [22, 45], ⟨279, true, (157991/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (48037/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [49, 61, 69, 29, 6, 4], ⟨157, true, (57327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [50, 62, 70, 30, 6, 3], ⟨579, true, (10179/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [50, 62, 70, 21, 26, 3, 29], ⟨679, true, (35053/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [47, 14, 68, 73, 29, 10], ⟨26, true, (107937/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 3, 17, 65, 68, 63, 62], ⟨347, true, (70527/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 4, 59, 61, 25, 31, 13], ⟨27, true, (15147/62500)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (15147/62500)⟩, ⟨347, true, (70527/500000)⟩, ⟨26, true, (107937/1000000)⟩, ⟨679, true, (35053/200000)⟩, ⟨579, true, (10179/100000)⟩, ⟨157, true, (57327/500000)⟩, ⟨13, true, (48037/125000)⟩, ⟨279, true, (157991/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [47, 5, 60, 62, 70, 46, 24], ⟨237, true, (48481/500000)⟩⟩, ⟨.polynomial 30, [1, 76, 68], ⟨25, true, (6693/15625)⟩⟩, ⟨.polynomial 54, [4, 73, 23], ⟨29, true, (168867/500000)⟩⟩, ⟨.polynomial 34, [75, 74, 6], ⟨79, true, (72253/200000)⟩⟩, ⟨.polynomial 35, [71, 23, 9], ⟨125, true, (466387/1000000)⟩⟩, ⟨.polynomial 36, [72, 12, 9], ⟨259, true, (352781/1000000)⟩⟩, ⟨.polynomial 37, [68, 66, 11], ⟨145, true, (150327/500000)⟩⟩, ⟨.polynomial 39, [5, 78, 4, 83, 57], ⟨26, true, (2159/20000)⟩⟩]
def state49 : List Endpoint := [⟨26, true, (2159/20000)⟩, ⟨145, true, (150327/500000)⟩, ⟨259, true, (352781/1000000)⟩, ⟨125, true, (466387/1000000)⟩, ⟨79, true, (72253/200000)⟩, ⟨29, true, (168867/500000)⟩, ⟨25, true, (6693/15625)⟩, ⟨237, true, (48481/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨26, true, (2159/20000)⟩, ⟨145, true, (150327/500000)⟩, ⟨259, true, (352781/1000000)⟩, ⟨125, true, (466387/1000000)⟩, ⟨79, true, (72253/200000)⟩, ⟨29, true, (168867/500000)⟩, ⟨25, true, (6693/15625)⟩, ⟨237, true, (48481/500000)⟩, ⟨27, true, (15147/62500)⟩, ⟨347, true, (70527/500000)⟩, ⟨13, true, (48037/125000)⟩, ⟨279, true, (157991/1000000)⟩, ⟨256, true, (5603/15625)⟩, ⟨59, true, (402477/1000000)⟩, ⟨15, true, (48037/125000)⟩, ⟨267, true, (10787/62500)⟩, ⟨247, true, (7287/62500)⟩, ⟨129, true, (28029/200000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 20, 23, 24, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [14, 38, 45, 3, 27], ⟨157, true, (114657/1000000)⟩⟩, ⟨.polynomial 42, [46, 3, 14, 39, 28], ⟨579, true, (20359/200000)⟩⟩, ⟨.polynomial 9, [39, 15, 31, 8, 19, 48, 25], ⟨269, true, (136821/1000000)⟩⟩, ⟨.polynomial 45, [42, 7, 34, 8, 19, 46, 27], ⟨127, true, (258759/1000000)⟩⟩, ⟨.polynomial 12, [7, 45, 41, 17, 16, 47, 29], ⟨156, true, (99163/500000)⟩⟩, ⟨.polynomial 58, [42, 9, 20, 48, 1, 46, 30], ⟨167, true, (128067/1000000)⟩⟩, ⟨.polynomial 13, [52, 23, 47, 9, 19, 43, 32], ⟨569, true, (3383/15625)⟩⟩, ⟨.polynomial 46, [43, 3, 8, 14, 42, 45, 28], ⟨247, true, (583/5000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (583/5000)⟩, ⟨569, true, (3383/15625)⟩, ⟨167, true, (128067/1000000)⟩, ⟨156, true, (99163/500000)⟩, ⟨127, true, (258759/1000000)⟩, ⟨269, true, (136821/1000000)⟩, ⟨579, true, (20359/200000)⟩, ⟨157, true, (114657/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [55, 39, 22, 17, 18, 41, 29], ⟨47, true, (7941/50000)⟩⟩, ⟨.polynomial 59, [57, 4, 29, 53, 56, 46, 36], ⟨136, true, (112009/1000000)⟩⟩, ⟨.polynomial 48, [10, 54, 47], ⟨12, true, (5879/20000)⟩⟩, ⟨.polynomial 19, [11, 52, 8], ⟨29, true, (337771/1000000)⟩⟩, ⟨.polynomial 49, [3, 57, 45], ⟨45, true, (17241/50000)⟩⟩, ⟨.polynomial 57, [0, 26, 32], ⟨49, true, (498297/1000000)⟩⟩, ⟨.polynomial 23, [60, 55, 7], ⟨59, true, (25157/62500)⟩⟩, ⟨.polynomial 60, [59, 57, 9], ⟨17, true, (314067/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (314067/1000000)⟩, ⟨59, true, (25157/62500)⟩, ⟨49, true, (498297/1000000)⟩, ⟨45, true, (17241/50000)⟩, ⟨29, true, (337771/1000000)⟩, ⟨12, true, (5879/20000)⟩, ⟨136, true, (112009/1000000)⟩, ⟨47, true, (7941/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 50, [54, 27, 14], ⟨259, true, (176393/500000)⟩⟩, ⟨.polynomial 61, [50, 48, 16], ⟨145, true, (300657/1000000)⟩⟩, ⟨.polynomial 62, [0], ⟨134, false, (699343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [46, 57, 64, 27, 4, 2], ⟨579, true, (101801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [46, 57, 64, 20, 11, 12, 51], ⟨467, true, (112187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [43, 14, 62, 67, 8, 7], ⟨46, true, (29701/250000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (29701/250000)⟩, ⟨467, true, (112187/1000000)⟩, ⟨579, true, (101801/1000000)⟩, ⟨134, false, (699343/1000000)⟩, ⟨145, true, (300657/1000000)⟩, ⟨259, true, (176393/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-337771/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-5879/20000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-25157/62500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((699343/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((699343/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-112009/1000000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-314067/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-112187/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-72253/200000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor21 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (4,7,1,0,2) true (49519369/25000000)
end CoordinateRelation30
def factor30 : Polynomial := [((69/100),[9]), ((32269369/25000000),[1, 9]), ((-69/100),[3, 8]), ((-32269369/25000000),[1, 3]), ((-49519369/25000000),[0]), ((49519369/25000000),[0, 8])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor34 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-29701/250000),[])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-101801/1000000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (337771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((337771/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (5879/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((5879/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (25157/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((25157/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (699343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((699343/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (300657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((300657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨136, true, (112009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((112009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (314067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((314067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (112187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((112187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (72253/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((72253/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 4 7 1 0 2 true (3049/10000) (1401/2500) (5421/10000) (49519369/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,7,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨147, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,1,0) true (1401/2500) (314067/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨17, true, (314067/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,2) true (5421/10000) (5879/20000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (5879/20000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨24, false, (69/100)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((69/100):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,4,7)) :=
      Bracket.read_sound (b := (2,4,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,4,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (29701/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((29701/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (101801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((101801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((110983/500000),(3877/15625)), ((479917/1000000),(501331/1000000)), ((22971/31250),(161171/200000)), ((314879/500000),(673093/1000000)), ((10301/15625),(807597/1000000)), ((161661/200000),(834467/1000000)), ((159529/1000000),(237591/1000000)), ((10673/25000),(504319/1000000)), ((541747/1000000),(166763/250000)), ((15361/20000),(844759/1000000)), ((954547/1000000),1), ((133481/500000),(394947/1000000)), ((37959/250000),(62187/200000)), ((959501/1000000),1)]

def box0 : Box := [((31/251),(182897/500000)), ((195189/500000),(31657/55000)), ((551953/1000000),(220/251)), ((23343/55000),(220/251)), ((116547/200000),(220/251)), ((317103/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((11957/62500),(31657/55000)), ((31/251),(83453/200000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(65347/500000)⟩, ⟨1,0,false,(182897/500000)⟩, ⟨1,1,true,(195189/500000)⟩, ⟨1,5,true,(317103/500000)⟩, ⟨2,4,true,(116547/200000)⟩, ⟨2,12,false,(83453/200000)⟩, ⟨3,2,true,(551953/1000000)⟩, ⟨3,11,true,(11957/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(182897/500000)), ((195189/500000),(31657/55000)), ((551953/1000000),(86427/100000)), ((23343/55000),(149197/200000)), ((116547/200000),(220/251)), ((317103/500000),(220/251)), ((31/251),(388287/1000000)), ((88279/250000),(310821/500000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((188963/250000),1), ((11957/62500),(31657/55000)), ((31/251),(83453/200000)), ((395927/500000),1)]
def cutGroup1 : List Cut := [⟨4,2,false,(86427/100000)⟩, ⟨4,10,true,(188963/250000)⟩, ⟨5,3,false,(376109/500000)⟩, ⟨6,3,false,(149197/200000)⟩, ⟨7,13,true,(186667/250000)⟩, ⟨8,13,true,(395927/500000)⟩, ⟨9,6,false,(388287/1000000)⟩, ⟨9,7,false,(310821/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(182897/500000)), ((409297/1000000),(31657/55000)), ((551953/1000000),(86427/100000)), ((23343/55000),(149197/200000)), ((116547/200000),(220/251)), ((677471/1000000),(220/251)), ((69149/500000),(237591/1000000)), ((88279/250000),(310821/500000)), ((208547/500000),(74633/100000)), ((16979/31250),(220/251)), ((188963/250000),1), ((11957/62500),(31657/55000)), ((31/251),(83453/200000)), ((395927/500000),1)]
def cutGroup2 : List Cut := [⟨10,8,true,(208547/500000)⟩, ⟨11,9,true,(252497/500000)⟩, ⟨12,9,true,(16979/31250)⟩, ⟨13,6,true,(69149/500000)⟩, ⟨14,8,false,(74633/100000)⟩, ⟨15,1,true,(409297/1000000)⟩, ⟨15,5,true,(677471/1000000)⟩, ⟨15,6,false,(237591/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(285473/1000000)), ((409297/1000000),(501331/1000000)), ((116547/200000),(86427/100000)), ((314879/500000),(149197/200000)), ((116547/200000),(86427/100000)), ((677471/1000000),(220/251)), ((69149/500000),(237591/1000000)), ((91977/250000),(504319/1000000)), ((471327/1000000),(74633/100000)), ((16979/31250),(220/251)), ((188963/250000),1), ((11957/62500),(31657/55000)), ((31/251),(83453/200000)), ((395927/500000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(504319/1000000)⟩, ⟨16,8,true,(471327/1000000)⟩, ⟨17,0,false,(285473/1000000)⟩, ⟨17,7,true,(91977/250000)⟩, ⟨18,2,true,(116547/200000)⟩, ⟨18,4,false,(86427/100000)⟩, ⟨19,1,false,(501331/1000000)⟩, ⟨19,3,true,(314879/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((204407/1000000),(285473/1000000)), ((409297/1000000),(501331/1000000)), ((22971/31250),(20707/25000)), ((314879/500000),(149197/200000)), ((116547/200000),(86427/100000)), ((677471/1000000),(220/251)), ((69149/500000),(237591/1000000)), ((91977/250000),(504319/1000000)), ((471327/1000000),(74633/100000)), ((16979/31250),(220/251)), ((926751/1000000),1), ((204407/1000000),(394947/1000000)), ((31/251),(83453/200000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨19,10,true,(453983/500000)⟩, ⟨20,10,true,(926751/1000000)⟩, ⟨21,13,true,(211/250)⟩, ⟨22,0,true,(204407/1000000)⟩, ⟨22,2,true,(22971/31250)⟩, ⟨23,11,true,(204407/1000000)⟩, ⟨24,2,false,(20707/25000)⟩, ⟨24,11,false,(394947/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((110983/500000),(3877/15625)), ((409297/1000000),(501331/1000000)), ((22971/31250),(20707/25000)), ((314879/500000),(149197/200000)), ((314879/500000),(20707/25000)), ((677471/1000000),(834467/1000000)), ((69149/500000),(237591/1000000)), ((91977/250000),(504319/1000000)), ((471327/1000000),(74633/100000)), ((154223/250000),(220/251)), ((926751/1000000),1), ((204407/1000000),(394947/1000000)), ((140137/1000000),(83453/200000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨25,4,false,(20707/25000)⟩, ⟨26,5,false,(868043/1000000)⟩, ⟨27,12,true,(140137/1000000)⟩, ⟨28,4,true,(314879/500000)⟩, ⟨29,5,false,(834467/1000000)⟩, ⟨30,9,true,(154223/250000)⟩, ⟨31,0,true,(110983/500000)⟩, ⟨1,0,false,(3877/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((110983/500000),(3877/15625)), ((479917/1000000),(501331/1000000)), ((22971/31250),(161171/200000)), ((314879/500000),(149197/200000)), ((328741/500000),(20707/25000)), ((161661/200000),(834467/1000000)), ((69149/500000),(237591/1000000)), ((91977/250000),(504319/1000000)), ((471327/1000000),(74633/100000)), ((154223/250000),(220/251)), ((954547/1000000),1), ((133481/500000),(394947/1000000)), ((37959/250000),(62187/200000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨1,1,true,(479917/1000000)⟩, ⟨1,5,true,(161661/200000)⟩, ⟨2,4,true,(328741/500000)⟩, ⟨2,12,false,(62187/200000)⟩, ⟨32,12,true,(37959/250000)⟩, ⟨3,11,true,(133481/500000)⟩, ⟨4,2,false,(161171/200000)⟩, ⟨4,10,true,(954547/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((110983/500000),(3877/15625)), ((479917/1000000),(501331/1000000)), ((22971/31250),(161171/200000)), ((314879/500000),(673093/1000000)), ((328741/500000),(807597/1000000)), ((161661/200000),(834467/1000000)), ((37959/250000),(237591/1000000)), ((402687/1000000),(504319/1000000)), ((512761/1000000),(74633/100000)), ((154223/250000),(844759/1000000)), ((954547/1000000),1), ((133481/500000),(394947/1000000)), ((37959/250000),(62187/200000)), ((959501/1000000),1)]
def cutGroup7 : List Cut := [⟨5,3,false,(673093/1000000)⟩, ⟨33,4,false,(807597/1000000)⟩, ⟨7,13,true,(238197/250000)⟩, ⟨8,13,true,(959501/1000000)⟩, ⟨34,6,true,(37959/250000)⟩, ⟨35,7,true,(402687/1000000)⟩, ⟨36,9,false,(844759/1000000)⟩, ⟨10,8,true,(512761/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨37,7,true,(10673/25000)⟩, ⟨37,8,true,(541747/1000000)⟩, ⟨11,9,true,(652437/1000000)⟩, ⟨12,9,true,(15361/20000)⟩, ⟨13,6,true,(159529/1000000)⟩, ⟨14,4,true,(10301/15625)⟩, ⟨14,8,false,(166763/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor15.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor15 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCQS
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
  exact coordinate_false p hbox hs hstate52


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpppp
