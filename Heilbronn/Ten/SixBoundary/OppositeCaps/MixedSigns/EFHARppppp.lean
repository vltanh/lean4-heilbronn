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

/-! The scalar contradiction of the HA/EF route Rppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppppp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (1,4,3,2,0) false (25281/15625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [[(-1,[145, 69]), (1,[156, 49]), (-1,[146, 59]), (-1,[456, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 6 0 4 5 9
def clause : Clause := [[(-1,[45, 169]), (-1,[459, 16]), (-1,[59, 146]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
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
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 50, 55, 53, 10], ⟨24, true, (217379/1000000)⟩⟩, ⟨.polynomial 1, [52, 46, 51, 49, 6], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 2, [58, 28, 54, 41, 11], ⟨235, true, (103043/1000000)⟩⟩, ⟨.polynomial 3, [53, 22, 1, 23, 4], ⟨47, true, (923/6250)⟩⟩, ⟨.polynomial 4, [54, 22, 47, 29, 9], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 5, [42, 21, 37, 0, 6], ⟨129, true, (106511/1000000)⟩⟩, ⟨.polynomial 6, [38, 55, 22, 5, 0, 4, 13], ⟨269, true, (32989/250000)⟩⟩, ⟨.polynomial 7, [22, 6, 38, 57, 1, 3, 13], ⟨127, true, (119723/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (119723/1000000)⟩, ⟨269, true, (32989/250000)⟩, ⟨129, true, (106511/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨47, true, (923/6250)⟩, ⟨235, true, (103043/1000000)⟩, ⟨46, true, (68553/500000)⟩, ⟨24, true, (217379/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 49, 40, 54, 43, 51, 20], ⟨156, true, (73607/500000)⟩⟩, ⟨.polynomial 9, [57, 3, 50, 45, 55, 41, 22], ⟨569, true, (31699/200000)⟩⟩, ⟨.polynomial 10, [52, 4, 50, 42, 51, 2, 23], ⟨679, true, (27103/250000)⟩⟩, ⟨.polynomial 11, [67, 2, 8, 56, 63, 43, 25], ⟨136, true, (657/6250)⟩⟩, ⟨.polynomial 12, [66, 53, 5], ⟨29, true, (79489/250000)⟩⟩, ⟨.polynomial 13, [20, 11, 58], ⟨146, false, (522883/1000000)⟩⟩, ⟨.polynomial 14, [21, 10, 34], ⟨17, false, (512309/1000000)⟩⟩, ⟨.polynomial 15, [63, 60, 6], ⟨15, true, (166607/500000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (166607/500000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨146, false, (522883/1000000)⟩, ⟨29, true, (79489/250000)⟩, ⟨136, true, (657/6250)⟩, ⟨679, true, (27103/250000)⟩, ⟨569, true, (31699/200000)⟩, ⟨156, true, (73607/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 57, 6], ⟨59, true, (68899/200000)⟩⟩, ⟨.polynomial 17, [59, 58, 6], ⟨79, true, (73603/250000)⟩⟩, ⟨.polynomial 18, [73, 3], ⟨27, true, (139279/1000000)⟩⟩, ⟨.polynomial 19, [63, 32], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 20, [2, 32], ⟨279, true, (128763/1000000)⟩⟩, ⟨.polynomial 21, [45, 7], ⟨145, true, (27279/200000)⟩⟩, ⟨.polynomial 22, [6], ⟨13, true, (166607/500000)⟩⟩, ⟨.polynomial 23, [], ⟨459, false, (249/1000)⟩⟩]
def state2 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨13, true, (166607/500000)⟩, ⟨145, true, (27279/200000)⟩, ⟨279, true, (128763/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨27, true, (139279/1000000)⟩, ⟨79, true, (73603/250000)⟩, ⟨59, true, (68899/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [39, 59, 72, 6, 68, 19, 43], ⟨179, true, (94821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [39, 58, 71, 80, 10, 62], ⟨156, true, (147273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [40, 59, 72, 81, 10, 60, 45], ⟨569, true, (186877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [41, 60, 73, 82, 72, 8], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [42, 61, 74, 83, 11, 8, 3], ⟨679, true, (36233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [37, 50, 74, 26, 29, 67], ⟨247, true, (15227/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [38, 51, 75, 27, 80, 26], ⟨479, true, (108307/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (108307/1000000)⟩, ⟨247, true, (15227/125000)⟩, ⟨679, true, (36233/250000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨569, true, (186877/1000000)⟩, ⟨156, true, (147273/1000000)⟩, ⟨179, true, (94821/1000000)⟩, ⟨19, false, (249/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 52, 76, 28, 15, 54, 50], ⟨579, true, (124061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [38, 6, 78, 81, 32, 71, 70], ⟨246, true, (54729/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [38, 6, 75, 82, 45, 36], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [39, 7, 76, 83, 43, 11], ⟨456, false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [40, 8, 77, 84, 43, 14, 31], ⟨146, false, (31583/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [41, 9, 78, 85, 42, 55], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [23, 9, 80, 83, 88, 34], ⟨46, true, (152791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [42, 7, 18, 8, 71, 60, 55], ⟨167, true, (30081/250000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (30081/250000)⟩, ⟨46, true, (152791/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (31583/62500)⟩, ⟨456, false, (53063/100000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (54729/250000)⟩, ⟨579, true, (124061/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (30081/250000)⟩, ⟨46, true, (152791/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (31583/62500)⟩, ⟨456, false, (53063/100000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (54729/250000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨479, true, (108307/1000000)⟩, ⟨679, true, (36233/250000)⟩, ⟨569, true, (186877/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨13, true, (166607/500000)⟩, ⟨145, true, (27279/200000)⟩, ⟨279, true, (128763/1000000)⟩, ⟨29, true, (79489/250000)⟩, ⟨136, true, (657/6250)⟩, ⟨149, true, (23039/200000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨24, true, (217379/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 17, 18, 19, 27, 28, 35, 37, 39, 40, 43, 44, 45, 46, 47, 50, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 67, 68, 69, 70, 72, 74, 78, 79, 81, 82, 83, 85, 87, 88, 89, 90, 92, 93, 94, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 31, 33, 36, 17, 32, 30], ⟨179, true, (96889/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [4, 1, 34, 35, 54, 2], ⟨47, true, (77921/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 11, 10, 35, 21, 58, 17], ⟨27, true, (161691/1000000)⟩⟩, ⟨.polynomial 25, [56, 31], ⟨124, true, (508099/1000000)⟩⟩, ⟨.polynomial 26, [1, 54, 47], ⟨25, true, (347691/1000000)⟩⟩, ⟨.polynomial 27, [3, 55, 41], ⟨45, true, (170921/500000)⟩⟩, ⟨.polynomial 28, [31, 4, 40], ⟨17, false, (504147/1000000)⟩⟩, ⟨.polynomial 29, [58, 53, 17], ⟨59, true, (372877/1000000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (372877/1000000)⟩, ⟨17, false, (504147/1000000)⟩, ⟨45, true, (170921/500000)⟩, ⟨25, true, (347691/1000000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨27, true, (161691/1000000)⟩, ⟨47, true, (77921/500000)⟩, ⟨179, true, (96889/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [55, 54, 17], ⟨79, true, (82733/250000)⟩⟩, ⟨.polynomial 31, [52, 23, 16], ⟨259, true, (10807/31250)⟩⟩, ⟨.polynomial 32, [44, 43, 10], ⟨146, true, (76581/250000)⟩⟩, ⟨.polynomial 33, [6, 57, 26, 62, 33], ⟨26, true, (93797/1000000)⟩⟩, ⟨.polynomial 34, [65, 59, 10, 61, 5], ⟨46, true, (15677/100000)⟩⟩, ⟨.polynomial 35, [66, 59, 0, 61, 37], ⟨16, true, (94267/1000000)⟩⟩, ⟨.polynomial 3, [67, 47, 1, 48, 17], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 36, [11, 48, 21, 49, 18], ⟨247, true, (133799/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (133799/1000000)⟩, ⟨47, true, (78287/500000)⟩, ⟨16, true, (94267/1000000)⟩, ⟨46, true, (15677/100000)⟩, ⟨26, true, (93797/1000000)⟩, ⟨146, true, (76581/250000)⟩, ⟨259, true, (10807/31250)⟩, ⟨79, true, (82733/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [69, 48, 64, 29, 39], ⟨149, true, (29253/250000)⟩⟩, ⟨.polynomial 5, [13, 47, 59, 0, 20], ⟨129, true, (28761/250000)⟩⟩, ⟨.polynomial 37, [57, 48, 34, 50, 20], ⟨139, true, (128091/1000000)⟩⟩, ⟨.polynomial 6, [61, 71, 49, 38, 1, 6, 44], ⟨269, true, (68257/500000)⟩⟩, ⟨.polynomial 38, [33, 66, 9, 12, 57, 68, 44], ⟨156, true, (182113/1000000)⟩⟩, ⟨.polynomial 11, [78, 0, 39, 7, 75, 63, 50], ⟨136, true, (110013/1000000)⟩⟩, ⟨.polynomial 39, [16, 52, 57, 8, 14, 11, 46], ⟨156, true, (23051/125000)⟩⟩, ⟨.polynomial 40, [78, 23, 64, 70, 35, 56, 48], ⟨367, true, (140927/1000000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (140927/1000000)⟩, ⟨156, true, (23051/125000)⟩, ⟨136, true, (110013/1000000)⟩, ⟨156, true, (182113/1000000)⟩, ⟨269, true, (68257/500000)⟩, ⟨139, true, (128091/1000000)⟩, ⟨129, true, (28761/250000)⟩, ⟨149, true, (29253/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [12, 70, 4], ⟨29, true, (323311/1000000)⟩⟩, ⟨.polynomial 13, [50, 12, 11], ⟨146, false, (7843/15625)⟩⟩, ⟨.polynomial 14, [51, 11, 60], ⟨17, false, (100683/200000)⟩⟩, ⟨.polynomial 15, [78, 13, 4], ⟨15, true, (14867/40000)⟩⟩, ⟨.polynomial 41, [14, 75, 28], ⟨17, true, (307591/1000000)⟩⟩, ⟨.polynomial 20, [20, 56], ⟨279, true, (4523/31250)⟩⟩, ⟨.polynomial 21, [67, 4], ⟨145, true, (17763/125000)⟩⟩, ⟨.polynomial 22, [3], ⟨13, true, (14867/40000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (14867/40000)⟩, ⟨145, true, (17763/125000)⟩, ⟨279, true, (4523/31250)⟩, ⟨17, true, (307591/1000000)⟩, ⟨15, true, (14867/40000)⟩, ⟨17, false, (100683/200000)⟩, ⟨146, false, (7843/15625)⟩, ⟨29, true, (323311/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [60, 74, 18, 20, 24, 22, 64], ⟨569, true, (41609/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [61, 75, 19, 21, 24, 3, 32], ⟨679, true, (39379/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [59, 68, 5, 19, 86, 17], ⟨479, true, (22009/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 12, 21, 86, 54, 79, 31], ⟨246, true, (3523/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [58, 3, 82, 87, 31, 11], ⟨26, true, (94551/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 37, 84, 23, 90, 22], ⟨46, true, (157527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [59, 3, 8, 22, 80, 27, 68], ⟨167, true, (64113/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [44, 70, 15, 77, 20, 71, 69], ⟨179, true, (24359/250000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (24359/250000)⟩, ⟨167, true, (64113/500000)⟩, ⟨46, true, (157527/1000000)⟩, ⟨26, true, (94551/1000000)⟩, ⟨246, true, (3523/15625)⟩, ⟨479, true, (22009/200000)⟩, ⟨679, true, (39379/250000)⟩, ⟨569, true, (41609/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (24359/250000)⟩, ⟨167, true, (64113/500000)⟩, ⟨46, true, (157527/1000000)⟩, ⟨26, true, (94551/1000000)⟩, ⟨246, true, (3523/15625)⟩, ⟨479, true, (22009/200000)⟩, ⟨679, true, (39379/250000)⟩, ⟨569, true, (41609/200000)⟩, ⟨13, true, (14867/40000)⟩, ⟨145, true, (17763/125000)⟩, ⟨146, false, (7843/15625)⟩, ⟨29, true, (323311/1000000)⟩, ⟨136, true, (110013/1000000)⟩, ⟨269, true, (68257/500000)⟩, ⟨16, true, (94267/1000000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨24, true, (217379/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 18, 20, 26, 36, 42, 45, 51, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [10, 1, 34, 35, 53, 2], ⟨47, true, (19721/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 7, 6, 35, 21, 4, 12], ⟨27, true, (41549/250000)⟩⟩, ⟨.polynomial 26, [0, 52, 46], ⟨25, true, (88049/250000)⟩⟩, ⟨.polynomial 42, [6, 17, 46], ⟨12, true, (140909/500000)⟩⟩, ⟨.polynomial 43, [7, 51, 17], ⟨29, true, (64813/200000)⟩⟩, ⟨.polynomial 27, [4, 55, 42], ⟨45, true, (42971/125000)⟩⟩, ⟨.polynomial 44, [32, 8, 20], ⟨146, false, (100239/200000)⟩⟩, ⟨.polynomial 28, [33, 6, 42], ⟨17, false, (502221/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, false, (502221/1000000)⟩, ⟨146, false, (100239/200000)⟩, ⟨45, true, (42971/125000)⟩, ⟨29, true, (64813/200000)⟩, ⟨12, true, (140909/500000)⟩, ⟨25, true, (88049/250000)⟩, ⟨27, true, (41549/250000)⟩, ⟨47, true, (19721/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [59, 55, 15], ⟨59, true, (78809/200000)⟩⟩, ⟨.polynomial 30, [57, 56, 15], ⟨79, true, (85879/250000)⟩⟩, ⟨.polynomial 32, [45, 44, 11], ⟨146, true, (157113/500000)⟩⟩, ⟨.polynomial 0, [67, 64, 7, 66, 38], ⟨24, true, (218587/1000000)⟩⟩, ⟨.polynomial 33, [9, 59, 7, 63, 35], ⟨26, true, (23823/250000)⟩⟩, ⟨.polynomial 34, [66, 61, 12, 27, 5], ⟨46, true, (79063/500000)⟩⟩, ⟨.polynomial 35, [67, 61, 0, 63, 39], ⟨16, true, (94417/1000000)⟩⟩, ⟨.polynomial 3, [68, 49, 1, 50, 8], ⟨47, true, (158117/1000000)⟩⟩]
def state11 : List Endpoint := [⟨47, true, (158117/1000000)⟩, ⟨16, true, (94417/1000000)⟩, ⟨46, true, (79063/500000)⟩, ⟨26, true, (23823/250000)⟩, ⟨24, true, (218587/1000000)⟩, ⟨146, true, (157113/500000)⟩, ⟨79, true, (85879/250000)⟩, ⟨59, true, (78809/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [31, 50, 20, 51, 9], ⟨247, true, (68059/500000)⟩⟩, ⟨.polynomial 4, [70, 50, 66, 26, 41], ⟨149, true, (14727/125000)⟩⟩, ⟨.polynomial 5, [33, 49, 61, 0, 11], ⟨129, true, (58071/500000)⟩⟩, ⟨.polynomial 37, [59, 50, 31, 52, 35], ⟨139, true, (129079/1000000)⟩⟩, ⟨.polynomial 6, [63, 72, 51, 8, 1, 6, 46], ⟨269, true, (137101/1000000)⟩⟩, ⟨.polynomial 38, [30, 68, 10, 12, 59, 70, 46], ⟨156, true, (194181/1000000)⟩⟩, ⟨.polynomial 11, [78, 0, 41, 7, 76, 65, 52], ⟨136, true, (55831/500000)⟩⟩, ⟨.polynomial 39, [17, 54, 59, 8, 14, 12, 48], ⟨156, true, (196073/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (196073/1000000)⟩, ⟨136, true, (55831/500000)⟩, ⟨156, true, (194181/1000000)⟩, ⟨269, true, (137101/1000000)⟩, ⟨139, true, (129079/1000000)⟩, ⟨129, true, (58071/500000)⟩, ⟨149, true, (14727/125000)⟩, ⟨247, true, (68059/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [79, 25, 66, 72, 32, 58, 50], ⟨367, true, (74323/500000)⟩⟩, ⟨.polynomial 12, [12, 72, 4], ⟨29, true, (325393/1000000)⟩⟩, ⟨.polynomial 13, [52, 12, 11], ⟨146, false, (250223/500000)⟩⟩, ⟨.polynomial 14, [53, 11, 62], ⟨17, false, (31367/62500)⟩⟩, ⟨.polynomial 15, [79, 13, 4], ⟨15, true, (38349/100000)⟩⟩, ⟨.polynomial 41, [14, 77, 30], ⟨17, true, (315643/1000000)⟩⟩, ⟨.polynomial 20, [20, 58], ⟨279, true, (150239/1000000)⟩⟩, ⟨.polynomial 21, [69, 4], ⟨145, true, (71257/500000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (71257/500000)⟩, ⟨279, true, (150239/1000000)⟩, ⟨17, true, (315643/1000000)⟩, ⟨15, true, (38349/100000)⟩, ⟨17, false, (31367/62500)⟩, ⟨146, false, (250223/500000)⟩, ⟨29, true, (325393/1000000)⟩, ⟨367, true, (74323/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [3], ⟨13, true, (38349/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [62, 76, 18, 20, 23, 2, 33], ⟨679, true, (80871/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [60, 23, 19, 20, 25, 70, 67], ⟨569, true, (218627/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [61, 70, 5, 19, 87, 17], ⟨479, true, (55227/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [60, 12, 21, 87, 24, 81, 51], ⟨246, true, (226833/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [60, 2, 84, 88, 34, 11], ⟨26, true, (95479/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 39, 86, 23, 91, 22], ⟨46, true, (158349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [61, 3, 8, 22, 82, 28, 70], ⟨167, true, (3273/25000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (3273/25000)⟩, ⟨46, true, (158349/1000000)⟩, ⟨26, true, (95479/1000000)⟩, ⟨246, true, (226833/1000000)⟩, ⟨479, true, (55227/500000)⟩, ⟨569, true, (218627/1000000)⟩, ⟨679, true, (80871/500000)⟩, ⟨13, true, (38349/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨167, true, (3273/25000)⟩, ⟨46, true, (158349/1000000)⟩, ⟨26, true, (95479/1000000)⟩, ⟨246, true, (226833/1000000)⟩, ⟨479, true, (55227/500000)⟩, ⟨569, true, (218627/1000000)⟩, ⟨679, true, (80871/500000)⟩, ⟨13, true, (38349/100000)⟩, ⟨145, true, (71257/500000)⟩, ⟨146, false, (250223/500000)⟩, ⟨29, true, (325393/1000000)⟩, ⟨367, true, (74323/500000)⟩, ⟨136, true, (55831/500000)⟩, ⟨269, true, (137101/1000000)⟩, ⟨139, true, (129079/1000000)⟩, ⟨16, true, (94417/1000000)⟩, ⟨24, true, (218587/1000000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 19, 20, 25, 28, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [19, 33, 11, 40, 14, 34, 32], ⟨179, true, (97561/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [10, 1, 36, 37, 55, 2], ⟨47, true, (31679/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [24, 8, 6, 37, 18, 4, 12], ⟨27, true, (42077/250000)⟩⟩, ⟨.polynomial 26, [0, 54, 48], ⟨25, true, (88577/250000)⟩⟩, ⟨.polynomial 42, [6, 19, 48], ⟨12, true, (17681/62500)⟩⟩, ⟨.polynomial 43, [7, 53, 18], ⟨29, true, (16279/50000)⟩⟩, ⟨.polynomial 27, [4, 57, 44], ⟨45, true, (68879/200000)⟩⟩, ⟨.polynomial 44, [34, 8, 22], ⟨146, false, (500223/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (500223/1000000)⟩, ⟨45, true, (68879/200000)⟩, ⟨29, true, (16279/50000)⟩, ⟨12, true, (17681/62500)⟩, ⟨25, true, (88577/250000)⟩, ⟨27, true, (42077/250000)⟩, ⟨47, true, (31679/200000)⟩, ⟨179, true, (97561/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [35, 6, 44], ⟨17, false, (250797/500000)⟩⟩, ⟨.polynomial 29, [61, 57, 14], ⟨59, true, (404627/1000000)⟩⟩, ⟨.polynomial 30, [59, 58, 16], ⟨79, true, (173871/500000)⟩⟩, ⟨.polynomial 32, [47, 46, 11], ⟨146, true, (7923/25000)⟩⟩, ⟨.polynomial 0, [69, 66, 7, 68, 40], ⟨24, true, (219049/1000000)⟩⟩, ⟨.polynomial 33, [9, 61, 7, 65, 37], ⟨26, true, (95803/1000000)⟩⟩, ⟨.polynomial 34, [68, 63, 12, 29, 5], ⟨46, true, (158489/1000000)⟩⟩, ⟨.polynomial 35, [69, 63, 0, 65, 41], ⟨16, true, (47229/500000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (47229/500000)⟩, ⟨46, true, (158489/1000000)⟩, ⟨26, true, (95803/1000000)⟩, ⟨24, true, (219049/1000000)⟩, ⟨146, true, (7923/25000)⟩, ⟨79, true, (173871/500000)⟩, ⟨59, true, (404627/1000000)⟩, ⟨17, false, (250797/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 3, [70, 51, 1, 52, 8], ⟨47, true, (39623/250000)⟩⟩, ⟨.polynomial 36, [34, 52, 20, 53, 9], ⟨247, true, (34159/250000)⟩⟩, ⟨.polynomial 4, [72, 52, 68, 26, 43], ⟨149, true, (58937/500000)⟩⟩, ⟨.polynomial 5, [36, 51, 63, 0, 11], ⟨129, true, (116379/1000000)⟩⟩, ⟨.polynomial 37, [61, 52, 32, 54, 38], ⟨139, true, (129411/1000000)⟩⟩, ⟨.polynomial 6, [65, 74, 53, 8, 1, 6, 48], ⟨269, true, (8579/62500)⟩⟩, ⟨.polynomial 38, [30, 70, 10, 12, 61, 72, 48], ⟨156, true, (99743/500000)⟩⟩, ⟨.polynomial 11, [80, 0, 44, 7, 78, 67, 54], ⟨136, true, (112383/1000000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (112383/1000000)⟩, ⟨156, true, (99743/500000)⟩, ⟨269, true, (8579/62500)⟩, ⟨139, true, (129411/1000000)⟩, ⟨129, true, (116379/1000000)⟩, ⟨149, true, (58937/500000)⟩, ⟨247, true, (34159/250000)⟩, ⟨47, true, (39623/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [17, 56, 61, 8, 14, 12, 50], ⟨156, true, (3147/15625)⟩⟩, ⟨.polynomial 40, [81, 25, 68, 74, 32, 60, 52], ⟨367, true, (151117/1000000)⟩⟩, ⟨.polynomial 12, [12, 74, 4], ⟨29, true, (326067/1000000)⟩⟩, ⟨.polynomial 13, [54, 12, 11], ⟨146, false, (250021/500000)⟩⟩, ⟨.polynomial 14, [55, 11, 64], ⟨17, false, (501497/1000000)⟩⟩, ⟨.polynomial 15, [81, 13, 4], ⟨15, true, (194433/500000)⟩⟩, ⟨.polynomial 41, [14, 79, 30], ⟨17, true, (159189/500000)⟩⟩, ⟨.polynomial 20, [20, 60], ⟨279, true, (19011/125000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (19011/125000)⟩, ⟨17, true, (159189/500000)⟩, ⟨15, true, (194433/500000)⟩, ⟨17, false, (501497/1000000)⟩, ⟨146, false, (250021/500000)⟩, ⟨29, true, (326067/1000000)⟩, ⟨367, true, (151117/1000000)⟩, ⟨156, true, (3147/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [71, 4], ⟨145, true, (4457/31250)⟩⟩, ⟨.polynomial 22, [3], ⟨13, true, (194433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [64, 78, 18, 20, 23, 2, 33], ⟨679, true, (20391/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [62, 23, 19, 20, 25, 72, 69], ⟨569, true, (112079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [63, 72, 5, 19, 89, 17], ⟨479, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [62, 12, 21, 89, 24, 83, 54], ⟨246, true, (113721/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [62, 2, 86, 90, 34, 11], ⟨26, true, (1498/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 39, 88, 23, 93, 22], ⟨46, true, (3171/20000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (3171/20000)⟩, ⟨26, true, (1498/15625)⟩, ⟨246, true, (113721/500000)⟩, ⟨479, true, (4421/40000)⟩, ⟨569, true, (112079/500000)⟩, ⟨679, true, (20391/125000)⟩, ⟨13, true, (194433/500000)⟩, ⟨145, true, (4457/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨46, true, (3171/20000)⟩, ⟨26, true, (1498/15625)⟩, ⟨246, true, (113721/500000)⟩, ⟨479, true, (4421/40000)⟩, ⟨569, true, (112079/500000)⟩, ⟨679, true, (20391/125000)⟩, ⟨13, true, (194433/500000)⟩, ⟨145, true, (4457/31250)⟩, ⟨279, true, (19011/125000)⟩, ⟨146, false, (250021/500000)⟩, ⟨29, true, (326067/1000000)⟩, ⟨367, true, (151117/1000000)⟩, ⟨136, true, (112383/1000000)⟩, ⟨269, true, (8579/62500)⟩, ⟨139, true, (129411/1000000)⟩, ⟨247, true, (34159/250000)⟩, ⟨16, true, (47229/500000)⟩, ⟨24, true, (219049/1000000)⟩, ⟨146, true, (7923/25000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 22, 24, 27, 28, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [25, 3, 8, 15, 46, 18, 34], ⟨167, true, (65927/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [22, 36, 12, 43, 15, 37, 35], ⟨179, true, (97603/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [11, 1, 39, 40, 58, 2], ⟨47, true, (991/6250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [27, 8, 6, 40, 20, 4, 13], ⟨27, true, (42267/250000)⟩⟩, ⟨.polynomial 26, [0, 57, 51], ⟨25, true, (88767/250000)⟩⟩, ⟨.polynomial 42, [6, 21, 51], ⟨12, true, (28333/100000)⟩⟩, ⟨.polynomial 43, [7, 56, 19], ⟨29, true, (40767/125000)⟩⟩, ⟨.polynomial 27, [4, 60, 47], ⟨45, true, (4307/12500)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (4307/12500)⟩, ⟨29, true, (40767/125000)⟩, ⟨12, true, (28333/100000)⟩, ⟨25, true, (88767/250000)⟩, ⟨27, true, (42267/250000)⟩, ⟨47, true, (991/6250)⟩, ⟨179, true, (97603/1000000)⟩, ⟨167, true, (65927/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [37, 8, 24], ⟨146, false, (499981/1000000)⟩⟩, ⟨.polynomial 28, [38, 6, 47], ⟨17, false, (501429/1000000)⟩⟩, ⟨.polynomial 29, [64, 60, 14], ⟨59, true, (205079/500000)⟩⟩, ⟨.polynomial 30, [62, 61, 16], ⟨79, true, (43641/125000)⟩⟩, ⟨.polynomial 32, [50, 49, 11], ⟨146, true, (158927/500000)⟩⟩, ⟨.polynomial 0, [72, 69, 7, 71, 43], ⟨24, true, (43847/200000)⟩⟩, ⟨.polynomial 33, [9, 64, 7, 68, 40], ⟨26, true, (95989/1000000)⟩⟩, ⟨.polynomial 34, [71, 66, 12, 31, 5], ⟨46, true, (31717/200000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (31717/200000)⟩, ⟨26, true, (95989/1000000)⟩, ⟨24, true, (43847/200000)⟩, ⟨146, true, (158927/500000)⟩, ⟨79, true, (43641/125000)⟩, ⟨59, true, (205079/500000)⟩, ⟨17, false, (501429/1000000)⟩, ⟨146, false, (499981/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [72, 66, 0, 68, 44], ⟨16, true, (23617/250000)⟩⟩, ⟨.polynomial 3, [73, 54, 1, 55, 8], ⟨47, true, (79293/500000)⟩⟩, ⟨.polynomial 36, [37, 55, 20, 56, 9], ⟨247, true, (27363/200000)⟩⟩, ⟨.polynomial 4, [75, 55, 71, 26, 46], ⟨149, true, (117889/1000000)⟩⟩, ⟨.polynomial 5, [39, 54, 66, 0, 11], ⟨129, true, (58219/500000)⟩⟩, ⟨.polynomial 37, [64, 55, 33, 57, 41], ⟨139, true, (129557/1000000)⟩⟩, ⟨.polynomial 6, [68, 77, 56, 8, 1, 6, 51], ⟨269, true, (68657/500000)⟩⟩, ⟨.polynomial 39, [15, 57, 62, 6, 12, 10, 51], ⟨156, true, (50993/250000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (50993/250000)⟩, ⟨269, true, (68657/500000)⟩, ⟨139, true, (129557/1000000)⟩, ⟨129, true, (58219/500000)⟩, ⟨149, true, (117889/1000000)⟩, ⟨247, true, (27363/200000)⟩, ⟨47, true, (79293/500000)⟩, ⟨16, true, (23617/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [82, 23, 69, 75, 30, 61, 53], ⟨367, true, (38033/250000)⟩⟩, ⟨.polynomial 12, [10, 75, 2], ⟨29, true, (326303/1000000)⟩⟩, ⟨.polynomial 13, [55, 10, 9], ⟨146, false, (15623/31250)⟩⟩, ⟨.polynomial 14, [56, 9, 65], ⟨17, false, (501403/1000000)⟩⟩, ⟨.polynomial 15, [82, 11, 4], ⟨15, true, (4893/12500)⟩⟩, ⟨.polynomial 41, [12, 80, 28], ⟨17, true, (159661/500000)⟩⟩, ⟨.polynomial 20, [18, 61], ⟨279, true, (76347/500000)⟩⟩, ⟨.polynomial 21, [72, 4], ⟨145, true, (142653/1000000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (142653/1000000)⟩, ⟨279, true, (76347/500000)⟩, ⟨17, true, (159661/500000)⟩, ⟨15, true, (4893/12500)⟩, ⟨17, false, (501403/1000000)⟩, ⟨146, false, (15623/31250)⟩, ⟨29, true, (326303/1000000)⟩, ⟨367, true, (38033/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [3], ⟨13, true, (4893/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [65, 79, 16, 18, 21, 2, 31], ⟨679, true, (163583/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [63, 21, 17, 18, 23, 73, 70], ⟨569, true, (226879/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [64, 73, 5, 17, 90, 15], ⟨479, true, (55271/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 12, 19, 90, 22, 84, 55], ⟨246, true, (113863/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [63, 2, 87, 91, 32, 11], ⟨26, true, (24003/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 37, 89, 21, 94, 20], ⟨46, true, (158601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [64, 3, 8, 20, 85, 26, 73], ⟨167, true, (132171/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (132171/1000000)⟩, ⟨46, true, (158601/1000000)⟩, ⟨26, true, (24003/250000)⟩, ⟨246, true, (113863/500000)⟩, ⟨479, true, (55271/500000)⟩, ⟨569, true, (226879/1000000)⟩, ⟨679, true, (163583/1000000)⟩, ⟨13, true, (4893/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨167, true, (132171/1000000)⟩, ⟨46, true, (158601/1000000)⟩, ⟨26, true, (24003/250000)⟩, ⟨246, true, (113863/500000)⟩, ⟨479, true, (55271/500000)⟩, ⟨569, true, (226879/1000000)⟩, ⟨679, true, (163583/1000000)⟩, ⟨13, true, (4893/12500)⟩, ⟨145, true, (142653/1000000)⟩, ⟨146, false, (15623/31250)⟩, ⟨29, true, (326303/1000000)⟩, ⟨367, true, (38033/250000)⟩, ⟨269, true, (68657/500000)⟩, ⟨139, true, (129557/1000000)⟩, ⟨16, true, (23617/250000)⟩, ⟨24, true, (43847/200000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 18, 23, 26, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [17, 31, 11, 38, 13, 32, 30], ⟨179, true, (97621/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [10, 1, 34, 35, 53, 2], ⟨47, true, (39651/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 8, 6, 35, 17, 4, 12], ⟨27, true, (21167/125000)⟩⟩, ⟨.polynomial 26, [0, 52, 46], ⟨25, true, (44417/125000)⟩⟩, ⟨.polynomial 42, [6, 18, 46], ⟨12, true, (7087/25000)⟩⟩, ⟨.polynomial 43, [7, 51, 17], ⟨29, true, (163163/500000)⟩⟩, ⟨.polynomial 27, [4, 55, 42], ⟨45, true, (86151/250000)⟩⟩, ⟨.polynomial 44, [32, 8, 21], ⟨146, false, (6249/12500)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (6249/12500)⟩, ⟨45, true, (86151/250000)⟩, ⟨29, true, (163163/500000)⟩, ⟨12, true, (7087/25000)⟩, ⟨25, true, (44417/125000)⟩, ⟨27, true, (21167/125000)⟩, ⟨47, true, (39651/250000)⟩, ⟨179, true, (97621/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [33, 6, 42], ⟨17, false, (100277/200000)⟩⟩, ⟨.polynomial 29, [59, 55, 14], ⟨59, true, (412879/1000000)⟩⟩, ⟨.polynomial 30, [57, 56, 16], ⟨79, true, (349583/1000000)⟩⟩, ⟨.polynomial 32, [45, 44, 11], ⟨146, true, (318171/1000000)⟩⟩, ⟨.polynomial 0, [67, 64, 7, 66, 38], ⟨24, true, (2193/10000)⟩⟩, ⟨.polynomial 33, [9, 59, 7, 63, 35], ⟨26, true, (96053/1000000)⟩⟩, ⟨.polynomial 34, [66, 61, 12, 28, 5], ⟨46, true, (15861/100000)⟩⟩, ⟨.polynomial 35, [67, 61, 0, 63, 39], ⟨16, true, (94471/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (94471/1000000)⟩, ⟨46, true, (15861/100000)⟩, ⟨26, true, (96053/1000000)⟩, ⟨24, true, (2193/10000)⟩, ⟨146, true, (318171/1000000)⟩, ⟨79, true, (349583/1000000)⟩, ⟨59, true, (412879/1000000)⟩, ⟨17, false, (100277/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [68, 49, 1, 50, 8], ⟨47, true, (15861/100000)⟩⟩, ⟨.polynomial 36, [33, 50, 20, 51, 9], ⟨247, true, (27377/200000)⟩⟩, ⟨.polynomial 45, [25, 50, 66, 57, 41], ⟨139, true, (64897/500000)⟩⟩, ⟨.polynomial 4, [71, 51, 67, 27, 42], ⟨149, true, (117893/1000000)⟩⟩, ⟨.polynomial 5, [36, 50, 62, 0, 12], ⟨129, true, (116453/1000000)⟩⟩, ⟨.polynomial 6, [63, 72, 51, 8, 0, 6, 46], ⟨269, true, (137329/1000000)⟩⟩, ⟨.polynomial 39, [15, 52, 57, 6, 12, 10, 46], ⟨156, true, (205163/1000000)⟩⟩, ⟨.polynomial 40, [77, 23, 64, 70, 30, 56, 48], ⟨367, true, (152569/1000000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (152569/1000000)⟩, ⟨156, true, (205163/1000000)⟩, ⟨269, true, (137329/1000000)⟩, ⟨129, true, (116453/1000000)⟩, ⟨149, true, (117893/1000000)⟩, ⟨139, true, (64897/500000)⟩, ⟨247, true, (27377/200000)⟩, ⟨47, true, (15861/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [10, 70, 2], ⟨29, true, (163191/500000)⟩⟩, ⟨.polynomial 13, [50, 10, 9], ⟨146, false, (124977/250000)⟩⟩, ⟨.polynomial 14, [51, 9, 60], ⟨17, false, (501379/1000000)⟩⟩, ⟨.polynomial 15, [77, 11, 4], ⟨15, true, (196317/500000)⟩⟩, ⟨.polynomial 41, [12, 75, 28], ⟨17, true, (159821/500000)⟩⟩, ⟨.polynomial 20, [18, 56], ⟨279, true, (152893/1000000)⟩⟩, ⟨.polynomial 21, [67, 4], ⟨145, true, (142661/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨13, true, (196317/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (196317/500000)⟩, ⟨145, true, (142661/1000000)⟩, ⟨279, true, (152893/1000000)⟩, ⟨17, true, (159821/500000)⟩, ⟨15, true, (196317/500000)⟩, ⟨17, false, (501379/1000000)⟩, ⟨146, false, (124977/250000)⟩, ⟨29, true, (163191/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [60, 74, 16, 18, 21, 2, 31], ⟨679, true, (81867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [58, 21, 17, 18, 23, 68, 65], ⟨569, true, (228163/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [59, 68, 5, 17, 85, 14], ⟨479, true, (110547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 12, 19, 85, 22, 79, 51], ⟨246, true, (56963/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [58, 2, 82, 86, 32, 11], ⟨26, true, (96061/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 37, 84, 21, 89, 20], ⟨46, true, (79307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [59, 3, 8, 20, 80, 26, 68], ⟨167, true, (66139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [56, 70, 15, 77, 20, 71, 69], ⟨179, true, (97651/1000000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (97651/1000000)⟩, ⟨167, true, (66139/500000)⟩, ⟨46, true, (79307/500000)⟩, ⟨26, true, (96061/1000000)⟩, ⟨246, true, (56963/250000)⟩, ⟨479, true, (110547/1000000)⟩, ⟨569, true, (228163/1000000)⟩, ⟨679, true, (81867/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨179, true, (97651/1000000)⟩, ⟨167, true, (66139/500000)⟩, ⟨46, true, (79307/500000)⟩, ⟨26, true, (96061/1000000)⟩, ⟨246, true, (56963/250000)⟩, ⟨479, true, (110547/1000000)⟩, ⟨569, true, (228163/1000000)⟩, ⟨679, true, (81867/500000)⟩, ⟨13, true, (196317/500000)⟩, ⟨145, true, (142661/1000000)⟩, ⟨146, false, (124977/250000)⟩, ⟨29, true, (163191/500000)⟩, ⟨269, true, (137329/1000000)⟩, ⟨16, true, (94471/1000000)⟩, ⟨24, true, (2193/10000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 18, 24, 27, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [10, 1, 32, 33, 50, 2], ⟨47, true, (31723/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [20, 8, 6, 33, 15, 4, 12], ⟨27, true, (169427/1000000)⟩⟩, ⟨.polynomial 26, [0, 49, 43], ⟨25, true, (355427/1000000)⟩⟩, ⟨.polynomial 42, [6, 16, 43], ⟨12, true, (70883/250000)⟩⟩, ⟨.polynomial 43, [7, 48, 16], ⟨29, true, (32639/100000)⟩⟩, ⟨.polynomial 27, [4, 52, 40], ⟨45, true, (68923/200000)⟩⟩, ⟨.polynomial 44, [30, 8, 19], ⟨146, false, (7811/15625)⟩⟩, ⟨.polynomial 28, [31, 6, 40], ⟨17, false, (250687/500000)⟩⟩]
def state30 : List Endpoint := [⟨17, false, (250687/500000)⟩, ⟨146, false, (7811/15625)⟩, ⟨45, true, (68923/200000)⟩, ⟨29, true, (32639/100000)⟩, ⟨12, true, (70883/250000)⟩, ⟨25, true, (355427/1000000)⟩, ⟨27, true, (169427/1000000)⟩, ⟨47, true, (31723/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 29, [56, 52, 14], ⟨59, true, (414163/1000000)⟩⟩, ⟨.polynomial 30, [54, 53, 16], ⟨79, true, (174867/500000)⟩⟩, ⟨.polynomial 32, [43, 42, 11], ⟨146, true, (159139/500000)⟩⟩, ⟨.polynomial 0, [64, 61, 7, 63, 36], ⟨24, true, (109661/500000)⟩⟩, ⟨.polynomial 33, [9, 56, 7, 60, 33], ⟨26, true, (3843/40000)⟩⟩, ⟨.polynomial 34, [63, 58, 12, 26, 5], ⟨46, true, (158617/1000000)⟩⟩, ⟨.polynomial 35, [64, 58, 0, 60, 37], ⟨16, true, (11809/125000)⟩⟩, ⟨.polynomial 3, [65, 47, 1, 48, 8], ⟨47, true, (158617/1000000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (158617/1000000)⟩, ⟨16, true, (11809/125000)⟩, ⟨46, true, (158617/1000000)⟩, ⟨26, true, (3843/40000)⟩, ⟨24, true, (109661/500000)⟩, ⟨146, true, (159139/500000)⟩, ⟨79, true, (174867/500000)⟩, ⟨59, true, (414163/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [31, 48, 20, 49, 9], ⟨247, true, (136913/1000000)⟩⟩, ⟨.polynomial 45, [25, 48, 63, 54, 39], ⟨139, true, (129963/1000000)⟩⟩, ⟨.polynomial 4, [68, 49, 64, 27, 40], ⟨149, true, (23579/200000)⟩⟩, ⟨.polynomial 5, [34, 48, 59, 0, 12], ⟨129, true, (116457/1000000)⟩⟩, ⟨.polynomial 6, [60, 69, 49, 8, 0, 6, 44], ⟨269, true, (68667/500000)⟩⟩, ⟨.polynomial 39, [15, 50, 55, 6, 12, 10, 44], ⟨156, true, (25713/125000)⟩⟩, ⟨.polynomial 40, [74, 23, 61, 67, 30, 54, 46], ⟨367, true, (152757/1000000)⟩⟩, ⟨.polynomial 12, [10, 67, 2], ⟨29, true, (326409/1000000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (326409/1000000)⟩, ⟨367, true, (152757/1000000)⟩, ⟨156, true, (25713/125000)⟩, ⟨269, true, (68667/500000)⟩, ⟨129, true, (116457/1000000)⟩, ⟨149, true, (23579/200000)⟩, ⟨139, true, (129963/1000000)⟩, ⟨247, true, (136913/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [48, 10, 9], ⟨146, false, (4999/10000)⟩⟩, ⟨.polynomial 14, [49, 9, 58], ⟨17, false, (125343/250000)⟩⟩, ⟨.polynomial 15, [74, 11, 4], ⟨15, true, (49147/125000)⟩⟩, ⟨.polynomial 41, [12, 72, 28], ⟨17, true, (1279/4000)⟩⟩, ⟨.polynomial 20, [18, 54], ⟨279, true, (152959/1000000)⟩⟩, ⟨.polynomial 22, [2], ⟨13, true, (49147/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [57, 70, 15, 17, 20, 1, 30], ⟨679, true, (81899/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [55, 20, 16, 17, 22, 65, 62], ⟨569, true, (228751/1000000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (228751/1000000)⟩, ⟨679, true, (81899/500000)⟩, ⟨13, true, (49147/125000)⟩, ⟨279, true, (152959/1000000)⟩, ⟨17, true, (1279/4000)⟩, ⟨15, true, (49147/125000)⟩, ⟨17, false, (125343/250000)⟩, ⟨146, false, (4999/10000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [56, 65, 4, 16, 81, 13], ⟨479, true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 11, 18, 81, 21, 75, 48], ⟨246, true, (227907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [55, 2, 78, 82, 31, 10], ⟨26, true, (48039/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [9, 36, 80, 20, 85, 19], ⟨46, true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [56, 3, 7, 19, 76, 25, 65], ⟨167, true, (132313/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [53, 67, 14, 73, 19, 68, 66], ⟨179, true, (97673/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [13, 1, 70, 71, 88, 2], ⟨47, true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [14, 2, 71, 72, 54, 5], ⟨247, true, (34231/250000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (34231/250000)⟩, ⟨47, true, (79309/500000)⟩, ⟨179, true, (97673/1000000)⟩, ⟨167, true, (132313/1000000)⟩, ⟨46, true, (79309/500000)⟩, ⟨26, true, (48039/500000)⟩, ⟨246, true, (227907/1000000)⟩, ⟨479, true, (110549/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨247, true, (34231/250000)⟩, ⟨47, true, (79309/500000)⟩, ⟨179, true, (97673/1000000)⟩, ⟨167, true, (132313/1000000)⟩, ⟨46, true, (79309/500000)⟩, ⟨26, true, (48039/500000)⟩, ⟨479, true, (110549/1000000)⟩, ⟨569, true, (228751/1000000)⟩, ⟨679, true, (81899/500000)⟩, ⟨13, true, (49147/125000)⟩, ⟨29, true, (326409/1000000)⟩, ⟨269, true, (68667/500000)⟩, ⟨149, true, (23579/200000)⟩, ⟨16, true, (11809/125000)⟩, ⟨24, true, (109661/500000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 19, 21, 25, 28, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [19, 8, 6, 32, 14, 5, 10], ⟨27, true, (169461/1000000)⟩⟩, ⟨.polynomial 26, [0, 48, 42], ⟨25, true, (355461/1000000)⟩⟩, ⟨.polynomial 42, [7, 15, 42], ⟨12, true, (5671/20000)⟩⟩, ⟨.polynomial 43, [8, 47, 14], ⟨29, true, (81603/250000)⟩⟩, ⟨.polynomial 27, [5, 51, 39], ⟨45, true, (172309/500000)⟩⟩, ⟨.polynomial 44, [29, 9, 18], ⟨146, false, (499899/1000000)⟩⟩, ⟨.polynomial 28, [30, 7, 39], ⟨17, false, (501371/1000000)⟩⟩, ⟨.polynomial 29, [55, 51, 14], ⟨59, true, (414751/1000000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (414751/1000000)⟩, ⟨17, false, (501371/1000000)⟩, ⟨146, false, (499899/1000000)⟩, ⟨45, true, (172309/500000)⟩, ⟨29, true, (81603/250000)⟩, ⟨12, true, (5671/20000)⟩, ⟨25, true, (355461/1000000)⟩, ⟨27, true, (169461/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [53, 52, 16], ⟨79, true, (174899/500000)⟩⟩, ⟨.polynomial 32, [42, 41, 12], ⟨146, true, (318313/1000000)⟩⟩, ⟨.polynomial 0, [63, 60, 7, 62, 35], ⟨24, true, (21933/100000)⟩⟩, ⟨.polynomial 33, [9, 55, 7, 59, 32], ⟨26, true, (96083/1000000)⟩⟩, ⟨.polynomial 45, [21, 43, 58, 49, 34], ⟨139, true, (130039/1000000)⟩⟩, ⟨.polynomial 5, [28, 42, 53, 25, 7], ⟨129, true, (58229/500000)⟩⟩, ⟨.polynomial 6, [54, 63, 43, 3, 0, 18, 38], ⟨269, true, (27467/200000)⟩⟩, ⟨.polynomial 39, [10, 44, 49, 28, 7, 5, 38], ⟨156, true, (41189/200000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (41189/200000)⟩, ⟨269, true, (27467/200000)⟩, ⟨129, true, (58229/500000)⟩, ⟨139, true, (130039/1000000)⟩, ⟨26, true, (96083/1000000)⟩, ⟨24, true, (21933/100000)⟩, ⟨146, true, (318313/1000000)⟩, ⟨79, true, (174899/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [68, 19, 55, 61, 25, 48, 40], ⟨367, true, (152837/1000000)⟩⟩, ⟨.polynomial 12, [5, 61, 2], ⟨29, true, (163209/500000)⟩⟩, ⟨.polynomial 20, [9, 44], ⟨279, true, (152987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [46, 59, 32, 7, 10, 0, 21], ⟨679, true, (16383/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [44, 10, 33, 24, 12, 54, 51], ⟨569, true, (114507/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [43, 5, 34, 69, 10, 63, 36], ⟨246, true, (227931/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [43, 1, 66, 70, 20, 4], ⟨26, true, (24021/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [43, 29, 4, 23, 63, 13, 52], ⟨167, true, (132327/1000000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (132327/1000000)⟩, ⟨26, true, (24021/250000)⟩, ⟨246, true, (227931/1000000)⟩, ⟨569, true, (114507/500000)⟩, ⟨679, true, (16383/100000)⟩, ⟨279, true, (152987/1000000)⟩, ⟨29, true, (163209/500000)⟩, ⟨367, true, (152837/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [40, 54, 7, 60, 11, 55, 53], ⟨179, true, (48841/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [19, 1, 57, 58, 40, 3], ⟨247, true, (136929/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [45, 6, 32, 58, 15, 3, 8], ⟨27, true, (6779/40000)⟩⟩, ⟨.polynomial 26, [0, 74, 68], ⟨25, true, (14219/40000)⟩⟩, ⟨.polynomial 42, [5, 41, 68], ⟨12, true, (70889/250000)⟩⟩, ⟨.polynomial 43, [6, 73, 14], ⟨29, true, (326419/1000000)⟩⟩, ⟨.polynomial 29, [78, 74, 9], ⟨59, true, (207507/500000)⟩⟩, ⟨.polynomial 30, [76, 75, 11], ⟨79, true, (34983/100000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (34983/100000)⟩, ⟨59, true, (207507/500000)⟩, ⟨29, true, (326419/1000000)⟩, ⟨12, true, (70889/250000)⟩, ⟨25, true, (14219/40000)⟩, ⟨27, true, (6779/40000)⟩, ⟨247, true, (136929/1000000)⟩, ⟨179, true, (48841/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨79, true, (34983/100000)⟩, ⟨59, true, (207507/500000)⟩, ⟨29, true, (326419/1000000)⟩, ⟨12, true, (70889/250000)⟩, ⟨25, true, (14219/40000)⟩, ⟨247, true, (136929/1000000)⟩, ⟨179, true, (48841/500000)⟩, ⟨167, true, (132327/1000000)⟩, ⟨269, true, (27467/200000)⟩, ⟨17, false, (501371/1000000)⟩, ⟨45, true, (172309/500000)⟩, ⟨47, true, (79309/500000)⟩, ⟨46, true, (79309/500000)⟩, ⟨479, true, (110549/1000000)⟩, ⟨16, true, (11809/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨235, true, (103043/1000000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 17, 25, 27, 33, 36, 38, 45, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [29, 28, 7], ⟨146, true, (318327/1000000)⟩⟩, ⟨.polynomial 0, [44, 41, 4, 43, 23], ⟨24, true, (54833/250000)⟩⟩, ⟨.polynomial 33, [6, 37, 4, 40, 21], ⟨26, true, (48043/500000)⟩⟩, ⟨.polynomial 39, [13, 29, 33, 17, 4, 2, 23], ⟨156, true, (206051/1000000)⟩⟩, ⟨.polynomial 12, [1, 39, 12], ⟨29, true, (326421/1000000)⟩⟩, ⟨.polynomial 20, [5, 28], ⟨279, true, (153001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [30, 38, 20, 3, 6, 0, 12], ⟨679, true, (32769/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [28, 6, 21, 19, 8, 37, 34], ⟨569, true, (229131/1000000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (229131/1000000)⟩, ⟨679, true, (32769/200000)⟩, ⟨279, true, (153001/1000000)⟩, ⟨29, true, (326421/1000000)⟩, ⟨156, true, (206051/1000000)⟩, ⟨26, true, (48043/500000)⟩, ⟨24, true, (54833/250000)⟩, ⟨146, true, (318327/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [26, 21, 2, 13, 40, 7, 34], ⟨167, true, (132333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [26, 2, 22, 37, 7, 6, 4], ⟨27, true, (169481/1000000)⟩⟩, ⟨.polynomial 26, [0, 47, 43], ⟨25, true, (355481/1000000)⟩⟩, ⟨.polynomial 29, [49, 46, 3], ⟨59, true, (415131/1000000)⟩⟩, ⟨.polynomial 46, [26, 48, 3], ⟨17, true, (63961/200000)⟩⟩, ⟨.polynomial 30, [49, 48, 6], ⟨79, true, (69969/200000)⟩⟩, ⟨.polynomial 33, [3, 49, 9, 52, 33], ⟨26, true, (96087/1000000)⟩⟩, ⟨.polynomial 11, [58, 11, 31, 29, 56, 47, 40], ⟨136, true, (11327/100000)⟩⟩]
def state40 : List Endpoint := [⟨136, true, (11327/100000)⟩, ⟨26, true, (96087/1000000)⟩, ⟨79, true, (69969/200000)⟩, ⟨17, true, (63961/200000)⟩, ⟨59, true, (415131/1000000)⟩, ⟨25, true, (355481/1000000)⟩, ⟨27, true, (169481/1000000)⟩, ⟨167, true, (132333/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨136, true, (11327/100000)⟩, ⟨26, true, (96087/1000000)⟩, ⟨79, true, (69969/200000)⟩, ⟨17, true, (63961/200000)⟩, ⟨59, true, (415131/1000000)⟩, ⟨17, false, (501371/1000000)⟩, ⟨47, true, (79309/500000)⟩, ⟨16, true, (11809/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨14, false, (189/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 25, 27, 30, 31, 37, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [1, 7, 16], ⟨12, true, (283559/1000000)⟩⟩, ⟨.polynomial 47, [11, 2, 17], ⟨16, false, (1527/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [11, 15, 5, 8, 6, 16, 13], ⟨579, true, (26557/200000)⟩⟩]
def state41 : List Endpoint := [⟨579, true, (26557/200000)⟩, ⟨16, false, (1527/6250)⟩, ⟨12, true, (283559/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-283559/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-415131/1000000),[])]
def factor4 : Polynomial := [(-1,[5, 12]), (1,[0, 12]), ((249/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-11809/125000),[])]
def factor9 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((1527/6250),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-11327/100000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-26557/200000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-63961/200000),[])]
def factor13 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((501371/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-69969/200000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor23 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (283559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((283559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (415131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((415131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, false, (249/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,9)) ≤ (((249/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (11809/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((11809/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (1527/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((1527/6250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (11327/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((11327/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (26557/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((26557/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (63961/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((63961/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (501371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((501371/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (69969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((69969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((81913/200000),(31657/55000)), ((158277/250000),(216327/250000)), ((630043/1000000),(220/251)), ((158277/250000),(216327/250000)), ((163501/200000),(220/251)), ((69229/500000),(237591/1000000)), ((92017/250000),(126019/250000)), ((449917/1000000),(359173/500000)), ((30241/62500),(156699/200000)), ((17261/20000),1), ((186031/1000000),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((188289/500000),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((149283/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(383847/1000000)⟩, ⟨0,1,true,(188289/500000)⟩, ⟨0,5,true,(616153/1000000)⟩, ⟨1,0,false,(144657/500000)⟩, ⟨1,13,true,(85467/100000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨3,4,true,(149283/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((188289/500000),(31657/55000)), ((538153/1000000),(216327/250000)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((371141/500000),1), ((186031/1000000),(31657/55000)), ((31/251),(91723/250000)), ((85467/100000),1)]
def cutGroup1 : List Cut := [⟨3,12,false,(100717/250000)⟩, ⟨4,12,false,(9803/25000)⟩, ⟨5,2,true,(538153/1000000)⟩, ⟨5,11,true,(186031/1000000)⟩, ⟨6,2,false,(216327/250000)⟩, ⟨6,10,true,(371141/500000)⟩, ⟨7,4,true,(158277/250000)⟩, ⟨7,12,false,(91723/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((188289/500000),(31657/55000)), ((538153/1000000),(216327/250000)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((62731/500000),(1539/4000)), ((88279/250000),(618509/1000000)), ((212357/500000),(789549/1000000)), ((30241/62500),(102957/125000)), ((371141/500000),1), ((186031/1000000),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨7,13,true,(237331/250000)⟩, ⟨8,6,true,(62731/500000)⟩, ⟨9,6,false,(1539/4000)⟩, ⟨10,7,false,(618509/1000000)⟩, ⟨11,9,false,(102957/125000)⟩, ⟨12,8,true,(212357/500000)⟩, ⟨13,8,false,(789549/1000000)⟩, ⟨14,9,true,(30241/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((81913/200000),(31657/55000)), ((538153/1000000),(216327/250000)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((69229/500000),(237591/1000000)), ((92017/250000),(126019/250000)), ((449917/1000000),(359173/500000)), ((30241/62500),(156699/200000)), ((371141/500000),1), ((186031/1000000),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨15,9,false,(156699/200000)⟩, ⟨16,6,true,(69229/500000)⟩, ⟨17,8,false,(359173/500000)⟩, ⟨18,1,true,(81913/200000)⟩, ⟨18,6,false,(237591/1000000)⟩, ⟨18,7,false,(126019/250000)⟩, ⟨19,8,true,(449917/1000000)⟩, ⟨20,7,true,(92017/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨21,2,true,(158277/250000)⟩, ⟨21,4,false,(216327/250000)⟩, ⟨22,3,true,(630043/1000000)⟩, ⟨22,10,true,(833983/1000000)⟩, ⟨23,10,true,(17261/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCQS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  exact coordinate_false p hbox hs hstate41


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppppp
