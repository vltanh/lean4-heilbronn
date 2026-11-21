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

/-! The scalar contradiction of the HA/EF route BoundsRmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.BoundsRmpmmp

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

def facts : List SFact := [Bracket.fact (5,2,6) false, Bracket.fact (0,5,6) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,6) true
    change 0 < sarea (W 0) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,6) false
    exact h
  let tb21 := (Bracket.fact (5,2,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (1287791061/2761000000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1287791061/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1287791061/2761000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (1,[45, 356]), (-1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (4,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (-1,[56, 249]), (1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 46, 43], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [38, 22, 37, 23, 3], ⟨247, true, (63581/500000)⟩⟩, ⟨.polynomial 2, [31, 23, 30, 24, 4], ⟨347, true, (9419/100000)⟩⟩, ⟨.polynomial 3, [52, 26, 49, 32, 15], ⟨356, true, (230817/1000000)⟩⟩, ⟨.polynomial 4, [30, 19, 29, 23, 3], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 5, [45, 51, 30, 59, 38, 54, 15], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 6, [31, 50, 21, 55, 1, 52, 16], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 7, [44, 50, 31, 59, 43, 53, 12], ⟨46, true, (2887/25000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (2887/25000)⟩, ⟨369, true, (65583/500000)⟩, ⟨236, true, (69211/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨356, true, (230817/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨247, true, (63581/500000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 38, 4, 58, 54, 46, 12], ⟨36, true, (25677/200000)⟩⟩, ⟨.polynomial 9, [35, 39, 34, 43, 5, 40, 16], ⟨156, true, (25677/200000)⟩⟩, ⟨.polynomial 10, [64, 35, 56, 50, 62, 36, 23], ⟨256, true, (69211/500000)⟩⟩, ⟨.polynomial 11, [0, 6, 41, 37, 45, 36, 19], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 12, [61, 33, 59, 9, 60, 34, 15], ⟨47, true, (23157/200000)⟩⟩, ⟨.polynomial 13, [4, 56, 38], ⟨13, true, (62877/200000)⟩⟩, ⟨.polynomial 14, [1, 59, 36], ⟨45, true, (60357/200000)⟩⟩, ⟨.polynomial 15, [61, 56, 3], ⟨59, true, (162787/500000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (162787/500000)⟩, ⟨45, true, (60357/200000)⟩, ⟨13, true, (62877/200000)⟩, ⟨47, true, (23157/200000)⟩, ⟨569, true, (69787/500000)⟩, ⟨256, true, (69211/500000)⟩, ⟨156, true, (25677/200000)⟩, ⟨36, true, (25677/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 49, 41], ⟨123, true, (162211/500000)⟩⟩, ⟨.polynomial 17, [11, 47, 10], ⟨239, true, (90647/250000)⟩⟩, ⟨.polynomial 18, [16, 53, 40], ⟨245, true, (156581/500000)⟩⟩, ⟨.polynomial 19, [8, 49, 7], ⟨259, true, (92749/250000)⟩⟩, ⟨.polynomial 20, [43, 20], ⟨469, true, (75897/500000)⟩⟩, ⟨.polynomial 21, [45], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [32, 12, 65, 68, 77, 3, 58], ⟨246, true, (911/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [33, 13, 66, 69, 74, 58, 55], ⟨267, true, (119209/1000000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (119209/1000000)⟩, ⟨246, true, (911/4000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (75897/500000)⟩, ⟨259, true, (92749/250000)⟩, ⟨245, true, (156581/500000)⟩, ⟨239, true, (90647/250000)⟩, ⟨123, true, (162211/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [32, 49, 57, 18, 22, 21, 45], ⟨467, true, (97981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [32, 18, 55, 19, 78, 11, 67], ⟨16, true, (60171/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [32, 48, 61, 24, 78, 18, 72], ⟨67, true, (96029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [29, 47, 48, 49, 8, 63], ⟨247, true, (66427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [29, 46, 3, 50, 83, 82, 80], ⟨27, true, (119387/1000000)⟩⟩, ⟨.polynomial 22, [20, 3, 54], ⟨13, true, (341727/1000000)⟩⟩, ⟨.polynomial 0, [76, 4, 20], ⟨15, true, (341727/1000000)⟩⟩, ⟨.polynomial 0, [41, 77, 5], ⟨156, false, (55831/125000)⟩⟩]
def state3 : List Endpoint := [⟨156, false, (55831/125000)⟩, ⟨15, true, (341727/1000000)⟩, ⟨13, true, (341727/1000000)⟩, ⟨27, true, (119387/1000000)⟩, ⟨247, true, (66427/500000)⟩, ⟨67, true, (96029/1000000)⟩, ⟨16, true, (60171/500000)⟩, ⟨467, true, (97981/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 23, [6, 5, 48], ⟨17, true, (309371/1000000)⟩⟩, ⟨.polynomial 24, [5, 68, 55], ⟨245, true, (159427/500000)⟩⟩, ⟨.polynomial 25, [11, 64, 13], ⟨249, true, (14767/31250)⟩⟩, ⟨.polynomial 26, [11, 65, 49], ⟨279, true, (305209/1000000)⟩⟩, ⟨.polynomial 27, [58, 11, 54], ⟨456, true, (283981/1000000)⟩⟩, ⟨.polynomial 28, [86, 11, 7, 83, 47], ⟨36, true, (144733/1000000)⟩⟩, ⟨.polynomial 1, [4, 59, 74, 60, 40], ⟨247, true, (133803/1000000)⟩⟩, ⟨.polynomial 29, [9, 60, 6, 67, 50], ⟨137, true, (223731/1000000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (223731/1000000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨36, true, (144733/1000000)⟩, ⟨456, true, (283981/1000000)⟩, ⟨279, true, (305209/1000000)⟩, ⟨249, true, (14767/31250)⟩, ⟨245, true, (159427/500000)⟩, ⟨17, true, (309371/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, true, (223731/1000000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨36, true, (144733/1000000)⟩, ⟨456, true, (283981/1000000)⟩, ⟨279, true, (305209/1000000)⟩, ⟨249, true, (14767/31250)⟩, ⟨156, false, (55831/125000)⟩, ⟨15, true, (341727/1000000)⟩, ⟨13, true, (341727/1000000)⟩, ⟨27, true, (119387/1000000)⟩, ⟨16, true, (60171/500000)⟩, ⟨267, true, (119209/1000000)⟩, ⟨246, true, (911/4000)⟩, ⟨134, false, (721/1000)⟩, ⟨259, true, (92749/250000)⟩, ⟨239, true, (90647/250000)⟩, ⟨123, true, (162211/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨45, true, (60357/200000)⟩, ⟨369, true, (65583/500000)⟩, ⟨347, true, (9419/100000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 16, 17, 18, 20, 22, 23, 24, 25, 33, 37, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 79, 81, 82, 85, 86, 89, 90, 92, 93, 94, 95, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 30, [7, 41, 10, 42, 32], ⟨156, true, (144733/1000000)⟩⟩, ⟨.polynomial 4, [43, 34, 42, 38, 7], ⟨139, true, (129651/1000000)⟩⟩, ⟨.polynomial 31, [21, 60, 47, 56, 17, 55, 30], ⟨236, true, (40061/250000)⟩⟩, ⟨.polynomial 6, [44, 20, 36, 57, 1, 56, 32], ⟨369, true, (138783/1000000)⟩⟩, ⟨.polynomial 32, [22, 49, 7, 59, 57, 9, 28], ⟨46, true, (130709/1000000)⟩⟩, ⟨.polynomial 10, [63, 46, 58, 21, 61, 47, 37], ⟨256, true, (144823/1000000)⟩⟩, ⟨.polynomial 33, [18, 4, 51, 50, 11, 47, 33], ⟨469, true, (10849/62500)⟩⟩, ⟨.polynomial 11, [1, 5, 52, 49, 21, 48, 34], ⟨569, true, (155363/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (155363/1000000)⟩, ⟨469, true, (10849/62500)⟩, ⟨256, true, (144823/1000000)⟩, ⟨46, true, (130709/1000000)⟩, ⟨369, true, (138783/1000000)⟩, ⟨236, true, (40061/250000)⟩, ⟨139, true, (129651/1000000)⟩, ⟨156, true, (144733/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [19, 6, 12, 49, 53, 8, 35], ⟨679, true, (97951/1000000)⟩⟩, ⟨.polynomial 12, [63, 48, 16, 29, 17, 49, 32], ⟨47, true, (64591/500000)⟩⟩, ⟨.polynomial 13, [12, 20, 51], ⟨13, true, (14323/40000)⟩⟩, ⟨.polynomial 14, [1, 63, 51], ⟨45, true, (157591/500000)⟩⟩, ⟨.polynomial 35, [65, 22, 11], ⟨15, true, (14323/40000)⟩⟩, ⟨.polynomial 15, [66, 63, 5], ⟨59, true, (341363/1000000)⟩⟩, ⟨.polynomial 16, [11, 60, 55], ⟨123, true, (86561/250000)⟩⟩, ⟨.polynomial 17, [12, 60, 11], ⟨239, true, (392027/1000000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (392027/1000000)⟩, ⟨123, true, (86561/250000)⟩, ⟨59, true, (341363/1000000)⟩, ⟨15, true, (14323/40000)⟩, ⟨45, true, (157591/500000)⟩, ⟨13, true, (14323/40000)⟩, ⟨47, true, (64591/500000)⟩, ⟨679, true, (97951/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [17, 63, 56], ⟨245, true, (319803/1000000)⟩⟩, ⟨.polynomial 19, [11, 62, 9], ⟨259, true, (196593/500000)⟩⟩, ⟨.polynomial 36, [29, 63, 9], ⟨279, true, (3877/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [51, 60, 29, 21, 6, 61], ⟨156, true, (36759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [49, 0, 30, 73, 74, 9], ⟨36, true, (36759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [50, 1, 31, 74, 80, 4, 69], ⟨246, true, (117639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [50, 14, 72, 75, 31, 69, 3], ⟨267, true, (129811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [50, 64, 69, 20, 24, 43, 62], ⟨467, true, (98917/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (98917/1000000)⟩, ⟨267, true, (129811/1000000)⟩, ⟨246, true, (117639/500000)⟩, ⟨36, true, (36759/250000)⟩, ⟨156, true, (36759/250000)⟩, ⟨279, true, (3877/12500)⟩, ⟨259, true, (196593/500000)⟩, ⟨245, true, (319803/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 20, 69, 21, 81, 13, 75], ⟨16, true, (62869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [50, 65, 72, 26, 81, 20, 78], ⟨67, true, (49041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [48, 64, 65, 66, 9, 74], ⟨247, true, (133961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [48, 63, 3, 67, 86, 85, 83], ⟨27, true, (14941/125000)⟩⟩, ⟨.polynomial 22, [7, 3, 69], ⟨13, true, (182887/500000)⟩⟩, ⟨.polynomial 0, [82, 4, 9], ⟨15, true, (182887/500000)⟩⟩, ⟨.polynomial 0, [59, 83, 5], ⟨156, false, (110313/250000)⟩⟩, ⟨.polynomial 23, [6, 5, 65], ⟨17, true, (15841/50000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (15841/50000)⟩, ⟨156, false, (110313/250000)⟩, ⟨15, true, (182887/500000)⟩, ⟨13, true, (182887/500000)⟩, ⟨27, true, (14941/125000)⟩, ⟨247, true, (133961/1000000)⟩, ⟨67, true, (49041/500000)⟩, ⟨16, true, (62869/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (15841/50000)⟩, ⟨156, false, (110313/250000)⟩, ⟨15, true, (182887/500000)⟩, ⟨13, true, (182887/500000)⟩, ⟨27, true, (14941/125000)⟩, ⟨247, true, (133961/1000000)⟩, ⟨16, true, (62869/500000)⟩, ⟨467, true, (98917/1000000)⟩, ⟨267, true, (129811/1000000)⟩, ⟨246, true, (117639/500000)⟩, ⟨259, true, (196593/500000)⟩, ⟨239, true, (392027/1000000)⟩, ⟨123, true, (86561/250000)⟩, ⟨59, true, (341363/1000000)⟩, ⟨45, true, (157591/500000)⟩, ⟨679, true, (97951/1000000)⟩, ⟨469, true, (10849/62500)⟩, ⟨369, true, (138783/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 16, 17, 18, 20, 23, 25, 28, 45, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [5, 46, 39], ⟨245, true, (319961/1000000)⟩⟩, ⟨.polynomial 25, [10, 45, 17], ⟨249, true, (250931/500000)⟩⟩, ⟨.polynomial 26, [10, 46, 17], ⟨279, true, (160381/500000)⟩⟩, ⟨.polynomial 27, [42, 10, 38], ⟨456, true, (284917/1000000)⟩⟩, ⟨.polynomial 28, [57, 10, 7, 56, 32], ⟨36, true, (38113/250000)⟩⟩, ⟨.polynomial 1, [4, 43, 52, 44, 26], ⟨247, true, (133987/1000000)⟩⟩, ⟨.polynomial 29, [9, 44, 6, 49, 35], ⟨137, true, (7221/31250)⟩⟩, ⟨.polynomial 30, [9, 47, 13, 48, 38], ⟨156, true, (38113/250000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (38113/250000)⟩, ⟨137, true, (7221/31250)⟩, ⟨247, true, (133987/1000000)⟩, ⟨36, true, (38113/250000)⟩, ⟨456, true, (284917/1000000)⟩, ⟨279, true, (160381/500000)⟩, ⟨249, true, (250931/500000)⟩, ⟨245, true, (319961/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [49, 40, 48, 44, 9], ⟨139, true, (32809/250000)⟩⟩, ⟨.polynomial 31, [26, 66, 53, 62, 20, 61, 36], ⟨236, true, (166397/1000000)⟩⟩, ⟨.polynomial 6, [50, 23, 42, 63, 1, 62, 38], ⟨369, true, (141231/1000000)⟩⟩, ⟨.polynomial 32, [25, 55, 7, 65, 63, 9, 34], ⟨46, true, (1361/10000)⟩⟩, ⟨.polynomial 10, [69, 52, 64, 24, 67, 53, 43], ⟨256, true, (73949/500000)⟩⟩, ⟨.polynomial 33, [22, 4, 57, 56, 11, 53, 39], ⟨469, true, (179759/1000000)⟩⟩, ⟨.polynomial 11, [1, 5, 58, 55, 24, 54, 40], ⟨569, true, (159449/1000000)⟩⟩, ⟨.polynomial 34, [23, 6, 12, 55, 59, 8, 41], ⟨679, true, (25893/250000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (25893/250000)⟩, ⟨569, true, (159449/1000000)⟩, ⟨469, true, (179759/1000000)⟩, ⟨256, true, (73949/500000)⟩, ⟨46, true, (1361/10000)⟩, ⟨369, true, (141231/1000000)⟩, ⟨236, true, (166397/1000000)⟩, ⟨139, true, (32809/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [69, 54, 18, 35, 19, 55, 38], ⟨47, true, (134317/1000000)⟩⟩, ⟨.polynomial 13, [12, 23, 57], ⟨13, true, (37119/100000)⟩⟩, ⟨.polynomial 14, [1, 69, 57], ⟨45, true, (320317/1000000)⟩⟩, ⟨.polynomial 35, [71, 25, 11], ⟨15, true, (37119/100000)⟩⟩, ⟨.polynomial 15, [72, 69, 5], ⟨59, true, (345449/1000000)⟩⟩, ⟨.polynomial 16, [11, 66, 61], ⟨123, true, (352397/1000000)⟩⟩, ⟨.polynomial 17, [12, 66, 11], ⟨239, true, (100157/250000)⟩⟩, ⟨.polynomial 18, [17, 69, 62], ⟨245, true, (319987/1000000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (319987/1000000)⟩, ⟨239, true, (100157/250000)⟩, ⟨123, true, (352397/1000000)⟩, ⟨59, true, (345449/1000000)⟩, ⟨15, true, (37119/100000)⟩, ⟨45, true, (320317/1000000)⟩, ⟨13, true, (37119/100000)⟩, ⟨47, true, (134317/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [11, 68, 9], ⟨259, true, (400347/1000000)⟩⟩, ⟨.polynomial 36, [33, 69, 9], ⟨279, true, (326383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [57, 66, 32, 21, 9, 45, 64], ⟨467, true, (12381/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [58, 67, 33, 22, 7, 68], ⟨156, true, (30643/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [56, 0, 34, 80, 81, 10], ⟨36, true, (30643/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 1, 35, 81, 87, 5, 76], ⟨246, true, (118307/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [57, 15, 79, 82, 34, 76, 4], ⟨267, true, (26459/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 20, 75, 21, 87, 13, 81], ⟨16, true, (63679/500000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (63679/500000)⟩, ⟨267, true, (26459/200000)⟩, ⟨246, true, (118307/500000)⟩, ⟨36, true, (30643/200000)⟩, ⟨156, true, (30643/200000)⟩, ⟨467, true, (12381/125000)⟩, ⟨279, true, (326383/1000000)⟩, ⟨259, true, (400347/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (63679/500000)⟩, ⟨267, true, (26459/200000)⟩, ⟨246, true, (118307/500000)⟩, ⟨36, true, (30643/200000)⟩, ⟨156, true, (30643/200000)⟩, ⟨467, true, (12381/125000)⟩, ⟨259, true, (400347/1000000)⟩, ⟨245, true, (319987/1000000)⟩, ⟨239, true, (100157/250000)⟩, ⟨123, true, (352397/1000000)⟩, ⟨59, true, (345449/1000000)⟩, ⟨45, true, (320317/1000000)⟩, ⟨679, true, (25893/250000)⟩, ⟨469, true, (179759/1000000)⟩, ⟨46, true, (1361/10000)⟩, ⟨369, true, (141231/1000000)⟩, ⟨247, true, (133987/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 16, 18, 20, 21, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [23, 38, 45, 16, 54, 14, 51], ⟨67, true, (98809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [21, 37, 38, 39, 8, 47], ⟨247, true, (133991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [21, 36, 7, 40, 59, 58, 56], ⟨27, true, (119547/1000000)⟩⟩, ⟨.polynomial 22, [6, 3, 42], ⟨13, true, (373573/1000000)⟩⟩, ⟨.polynomial 0, [55, 4, 8], ⟨15, true, (373573/1000000)⟩⟩, ⟨.polynomial 0, [32, 56, 5], ⟨156, false, (27477/62500)⟩⟩, ⟨.polynomial 23, [6, 5, 38], ⟨17, true, (319167/1000000)⟩⟩, ⟨.polynomial 24, [5, 52, 45], ⟨245, true, (319991/1000000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (319991/1000000)⟩, ⟨17, true, (319167/1000000)⟩, ⟨156, false, (27477/62500)⟩, ⟨15, true, (373573/1000000)⟩, ⟨13, true, (373573/1000000)⟩, ⟨27, true, (119547/1000000)⟩, ⟨247, true, (133991/1000000)⟩, ⟨67, true, (98809/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [10, 51, 21], ⟨249, true, (509373/1000000)⟩⟩, ⟨.polynomial 26, [10, 52, 21], ⟨279, true, (328867/1000000)⟩⟩, ⟨.polynomial 27, [48, 15, 44], ⟨456, true, (35631/125000)⟩⟩, ⟨.polynomial 28, [63, 11, 7, 62, 38], ⟨36, true, (154851/1000000)⟩⟩, ⟨.polynomial 1, [4, 49, 58, 50, 32], ⟨247, true, (16749/125000)⟩⟩, ⟨.polynomial 29, [9, 50, 6, 55, 41], ⟨137, true, (58353/250000)⟩⟩, ⟨.polynomial 30, [9, 53, 14, 54, 44], ⟨156, true, (154851/1000000)⟩⟩, ⟨.polynomial 4, [55, 46, 54, 50, 9], ⟨139, true, (3293/25000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (3293/25000)⟩, ⟨156, true, (154851/1000000)⟩, ⟨137, true, (58353/250000)⟩, ⟨247, true, (16749/125000)⟩, ⟨36, true, (154851/1000000)⟩, ⟨456, true, (35631/125000)⟩, ⟨279, true, (328867/1000000)⟩, ⟨249, true, (509373/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [31, 72, 59, 68, 24, 67, 42], ⟨236, true, (168253/1000000)⟩⟩, ⟨.polynomial 6, [56, 27, 48, 69, 1, 68, 44], ⟨369, true, (227/1600)⟩⟩, ⟨.polynomial 32, [29, 61, 7, 71, 69, 9, 40], ⟨46, true, (68839/500000)⟩⟩, ⟨.polynomial 10, [75, 58, 70, 28, 73, 59, 49], ⟨256, true, (29753/200000)⟩⟩, ⟨.polynomial 33, [22, 4, 63, 62, 11, 59, 45], ⟨469, true, (181257/1000000)⟩⟩, ⟨.polynomial 11, [1, 5, 64, 61, 27, 60, 46], ⟨569, true, (8037/50000)⟩⟩, ⟨.polynomial 34, [23, 6, 12, 61, 65, 8, 47], ⟨679, true, (52817/500000)⟩⟩, ⟨.polynomial 12, [75, 60, 18, 41, 19, 61, 44], ⟨47, true, (135983/1000000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (135983/1000000)⟩, ⟨679, true, (52817/500000)⟩, ⟨569, true, (8037/50000)⟩, ⟨469, true, (181257/1000000)⟩, ⟨256, true, (29753/200000)⟩, ⟨46, true, (68839/500000)⟩, ⟨369, true, (227/1600)⟩, ⟨236, true, (168253/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [12, 24, 63], ⟨13, true, (375209/1000000)⟩⟩, ⟨.polynomial 14, [1, 75, 63], ⟨45, true, (321983/1000000)⟩⟩, ⟨.polynomial 35, [77, 26, 11], ⟨15, true, (375209/1000000)⟩⟩, ⟨.polynomial 15, [78, 75, 5], ⟨59, true, (17337/50000)⟩⟩, ⟨.polynomial 16, [11, 72, 67], ⟨123, true, (354253/1000000)⟩⟩, ⟨.polynomial 17, [12, 72, 11], ⟨239, true, (50391/125000)⟩⟩, ⟨.polynomial 18, [17, 75, 68], ⟨245, true, (39999/125000)⟩⟩, ⟨.polynomial 19, [11, 74, 9], ⟨259, true, (80501/200000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (80501/200000)⟩, ⟨245, true, (39999/125000)⟩, ⟨239, true, (50391/125000)⟩, ⟨123, true, (354253/1000000)⟩, ⟨59, true, (17337/50000)⟩, ⟨15, true, (375209/1000000)⟩, ⟨45, true, (321983/1000000)⟩, ⟨13, true, (375209/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [33, 75, 9], ⟨279, true, (330929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [63, 72, 33, 21, 9, 51, 70], ⟨467, true, (49643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [64, 73, 34, 22, 7, 74], ⟨156, true, (155081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [62, 0, 35, 86, 87, 10], ⟨36, true, (155081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 1, 36, 87, 93, 5, 82], ⟨246, true, (118503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [63, 15, 85, 88, 34, 82, 4], ⟨267, true, (2078/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 20, 81, 21, 93, 13, 87], ⟨16, true, (25571/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [62, 77, 84, 26, 93, 20, 90], ⟨67, true, (99021/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (99021/1000000)⟩, ⟨16, true, (25571/200000)⟩, ⟨267, true, (2078/15625)⟩, ⟨246, true, (118503/500000)⟩, ⟨36, true, (155081/1000000)⟩, ⟨156, true, (155081/1000000)⟩, ⟨467, true, (49643/500000)⟩, ⟨279, true, (330929/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (99021/1000000)⟩, ⟨16, true, (25571/200000)⟩, ⟨267, true, (2078/15625)⟩, ⟨246, true, (118503/500000)⟩, ⟨36, true, (155081/1000000)⟩, ⟨156, true, (155081/1000000)⟩, ⟨467, true, (49643/500000)⟩, ⟨259, true, (80501/200000)⟩, ⟨245, true, (39999/125000)⟩, ⟨239, true, (50391/125000)⟩, ⟨123, true, (354253/1000000)⟩, ⟨59, true, (17337/50000)⟩, ⟨45, true, (321983/1000000)⟩, ⟨679, true, (52817/500000)⟩, ⟨469, true, (181257/1000000)⟩, ⟨369, true, (227/1600)⟩, ⟨247, true, (16749/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 17, 19, 22, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [19, 34, 6, 37, 56, 55, 53], ⟨27, true, (119583/1000000)⟩⟩, ⟨.polynomial 22, [5, 2, 39], ⟨13, true, (5874/15625)⟩⟩, ⟨.polynomial 0, [52, 3, 7], ⟨15, true, (5874/15625)⟩⟩, ⟨.polynomial 0, [30, 53, 4], ⟨156, false, (87827/200000)⟩⟩, ⟨.polynomial 23, [5, 4, 36], ⟨17, true, (79969/250000)⟩⟩, ⟨.polynomial 25, [8, 47, 19], ⟨249, true, (511263/1000000)⟩⟩, ⟨.polynomial 26, [8, 48, 19], ⟨279, true, (165813/500000)⟩⟩, ⟨.polynomial 27, [44, 13, 41], ⟨456, true, (142643/500000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (142643/500000)⟩, ⟨279, true, (165813/500000)⟩, ⟨249, true, (511263/1000000)⟩, ⟨17, true, (79969/250000)⟩, ⟨156, false, (87827/200000)⟩, ⟨15, true, (5874/15625)⟩, ⟨13, true, (5874/15625)⟩, ⟨27, true, (119583/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [59, 9, 6, 58, 35], ⟨36, true, (77791/500000)⟩⟩, ⟨.polynomial 29, [7, 45, 4, 50, 37], ⟨137, true, (5853/25000)⟩⟩, ⟨.polynomial 30, [7, 48, 11, 49, 40], ⟨156, true, (77791/500000)⟩⟩, ⟨.polynomial 4, [50, 42, 49, 46, 7], ⟨139, true, (131869/1000000)⟩⟩, ⟨.polynomial 31, [27, 67, 54, 63, 21, 62, 38], ⟨236, true, (84387/500000)⟩⟩, ⟨.polynomial 6, [51, 24, 44, 64, 1, 63, 40], ⟨369, true, (71039/500000)⟩⟩, ⟨.polynomial 32, [26, 56, 6, 66, 64, 8, 36], ⟨46, true, (138147/1000000)⟩⟩, ⟨.polynomial 10, [70, 53, 65, 25, 68, 54, 45], ⟨256, true, (74513/500000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (74513/500000)⟩, ⟨46, true, (138147/1000000)⟩, ⟨369, true, (71039/500000)⟩, ⟨236, true, (84387/500000)⟩, ⟨139, true, (131869/1000000)⟩, ⟨156, true, (77791/500000)⟩, ⟨137, true, (5853/25000)⟩, ⟨36, true, (77791/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [19, 4, 58, 57, 10, 54, 41], ⟨469, true, (36331/200000)⟩⟩, ⟨.polynomial 11, [1, 5, 59, 56, 24, 55, 42], ⟨569, true, (16113/100000)⟩⟩, ⟨.polynomial 34, [20, 6, 11, 56, 60, 8, 43], ⟨679, true, (26573/250000)⟩⟩, ⟨.polynomial 12, [70, 55, 16, 37, 17, 56, 40], ⟨47, true, (136487/1000000)⟩⟩, ⟨.polynomial 13, [11, 21, 58], ⟨13, true, (376437/1000000)⟩⟩, ⟨.polynomial 14, [1, 70, 58], ⟨45, true, (322487/1000000)⟩⟩, ⟨.polynomial 35, [72, 23, 11], ⟨15, true, (376437/1000000)⟩⟩, ⟨.polynomial 15, [73, 70, 5], ⟨59, true, (34713/100000)⟩⟩]
def state20 : List Endpoint := [⟨59, true, (34713/100000)⟩, ⟨15, true, (376437/1000000)⟩, ⟨45, true, (322487/1000000)⟩, ⟨13, true, (376437/1000000)⟩, ⟨47, true, (136487/1000000)⟩, ⟨679, true, (26573/250000)⟩, ⟨569, true, (16113/100000)⟩, ⟨469, true, (36331/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [11, 67, 62], ⟨123, true, (177387/500000)⟩⟩, ⟨.polynomial 17, [12, 67, 11], ⟨239, true, (100963/250000)⟩⟩, ⟨.polynomial 19, [10, 68, 8], ⟨259, true, (100789/250000)⟩⟩, ⟨.polynomial 36, [29, 69, 8], ⟨279, true, (83071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [58, 66, 29, 19, 8, 46, 64], ⟨467, true, (49679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [59, 67, 30, 20, 6, 68], ⟨156, true, (155653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [57, 0, 31, 80, 81, 9], ⟨36, true, (155653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 1, 32, 81, 87, 39, 76], ⟨246, true, (118563/500000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (118563/500000)⟩, ⟨36, true, (155653/1000000)⟩, ⟨156, true, (155653/1000000)⟩, ⟨467, true, (49679/500000)⟩, ⟨279, true, (83071/250000)⟩, ⟨259, true, (100789/250000)⟩, ⟨239, true, (100963/250000)⟩, ⟨123, true, (177387/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,5, true⟩, [59, 2, 33, 82, 61, 52], ⟨456, false, (537757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [59, 15, 80, 83, 32, 77, 5], ⟨267, true, (133207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 20, 76, 21, 88, 13, 82], ⟨16, true, (64003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [58, 72, 79, 51, 88, 20, 85], ⟨67, true, (19817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 70, 7, 73, 92, 91, 89], ⟨27, true, (119607/1000000)⟩⟩, ⟨.polynomial 22, [6, 2, 75], ⟨13, true, (376659/1000000)⟩⟩, ⟨.polynomial 0, [88, 3, 8], ⟨15, true, (376659/1000000)⟩⟩, ⟨.polynomial 0, [66, 89, 4], ⟨156, false, (54873/125000)⟩⟩]
def state22 : List Endpoint := [⟨156, false, (54873/125000)⟩, ⟨15, true, (376659/1000000)⟩, ⟨13, true, (376659/1000000)⟩, ⟨27, true, (119607/1000000)⟩, ⟨67, true, (19817/200000)⟩, ⟨16, true, (64003/500000)⟩, ⟨267, true, (133207/1000000)⟩, ⟨456, false, (537757/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨156, false, (54873/125000)⟩, ⟨15, true, (376659/1000000)⟩, ⟨13, true, (376659/1000000)⟩, ⟨27, true, (119607/1000000)⟩, ⟨67, true, (19817/200000)⟩, ⟨16, true, (64003/500000)⟩, ⟨267, true, (133207/1000000)⟩, ⟨246, true, (118563/500000)⟩, ⟨467, true, (49679/500000)⟩, ⟨259, true, (100789/250000)⟩, ⟨239, true, (100963/250000)⟩, ⟨123, true, (177387/500000)⟩, ⟨59, true, (34713/100000)⟩, ⟨45, true, (322487/1000000)⟩, ⟨679, true, (26573/250000)⟩, ⟨469, true, (36331/200000)⟩, ⟨369, true, (71039/500000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 18, 21, 23, 26, 48, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [5, 4, 33], ⟨17, true, (320091/1000000)⟩⟩, ⟨.polynomial 25, [8, 44, 16], ⟨249, true, (511781/1000000)⟩⟩, ⟨.polynomial 26, [8, 45, 16], ⟨279, true, (332499/1000000)⟩⟩, ⟨.polynomial 27, [41, 11, 38], ⟨456, true, (142679/500000)⟩⟩, ⟨.polynomial 28, [56, 9, 6, 55, 32], ⟨36, true, (77903/500000)⟩⟩, ⟨.polynomial 29, [7, 42, 4, 47, 34], ⟨137, true, (7323/31250)⟩⟩, ⟨.polynomial 30, [7, 45, 11, 46, 37], ⟨156, true, (77903/500000)⟩⟩, ⟨.polynomial 4, [47, 39, 46, 43, 7], ⟨139, true, (65957/500000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (65957/500000)⟩, ⟨156, true, (77903/500000)⟩, ⟨137, true, (7323/31250)⟩, ⟨36, true, (77903/500000)⟩, ⟨456, true, (142679/500000)⟩, ⟨279, true, (332499/1000000)⟩, ⟨249, true, (511781/1000000)⟩, ⟨17, true, (320091/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [24, 64, 51, 60, 18, 59, 35], ⟨236, true, (16893/100000)⟩⟩, ⟨.polynomial 6, [48, 21, 41, 61, 1, 60, 37], ⟨369, true, (142139/1000000)⟩⟩, ⟨.polynomial 32, [23, 53, 6, 63, 61, 8, 33], ⟨46, true, (69141/500000)⟩⟩, ⟨.polynomial 10, [67, 50, 62, 22, 65, 51, 42], ⟨256, true, (1491/10000)⟩⟩, ⟨.polynomial 33, [19, 4, 55, 54, 10, 51, 38], ⟨469, true, (22721/125000)⟩⟩, ⟨.polynomial 11, [1, 5, 56, 53, 22, 52, 39], ⟨569, true, (80623/500000)⟩⟩, ⟨.polynomial 34, [20, 6, 11, 53, 57, 8, 40], ⟨679, true, (106497/1000000)⟩⟩, ⟨.polynomial 12, [67, 52, 16, 35, 17, 53, 37], ⟨47, true, (68321/500000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (68321/500000)⟩, ⟨679, true, (106497/1000000)⟩, ⟨569, true, (80623/500000)⟩, ⟨469, true, (22721/125000)⟩, ⟨256, true, (1491/10000)⟩, ⟨46, true, (69141/500000)⟩, ⟨369, true, (142139/1000000)⟩, ⟨236, true, (16893/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [11, 21, 55], ⟨13, true, (94203/250000)⟩⟩, ⟨.polynomial 14, [1, 67, 55], ⟨45, true, (161321/500000)⟩⟩, ⟨.polynomial 35, [69, 23, 11], ⟨15, true, (94203/250000)⟩⟩, ⟨.polynomial 15, [70, 67, 5], ⟨59, true, (173623/500000)⟩⟩, ⟨.polynomial 16, [11, 64, 59], ⟨123, true, (35493/100000)⟩⟩, ⟨.polynomial 17, [12, 64, 11], ⟨239, true, (404069/1000000)⟩⟩, ⟨.polynomial 19, [10, 65, 8], ⟨259, true, (201673/500000)⟩⟩, ⟨.polynomial 36, [29, 66, 8], ⟨279, true, (10397/31250)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (10397/31250)⟩, ⟨259, true, (201673/500000)⟩, ⟨239, true, (404069/1000000)⟩, ⟨123, true, (35493/100000)⟩, ⟨59, true, (173623/500000)⟩, ⟨15, true, (94203/250000)⟩, ⟨45, true, (161321/500000)⟩, ⟨13, true, (94203/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [55, 63, 29, 19, 8, 44, 61], ⟨467, true, (4969/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [56, 64, 30, 20, 6, 65], ⟨156, true, (155827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [54, 0, 31, 77, 78, 9], ⟨36, true, (155827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 1, 32, 78, 84, 44, 73], ⟨246, true, (237163/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,5, true⟩, [56, 2, 33, 79, 58, 49], ⟨456, false, (537599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [56, 15, 77, 80, 32, 74, 5], ⟨267, true, (133277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 20, 73, 21, 85, 13, 79], ⟨16, true, (128053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [55, 69, 76, 49, 85, 20, 82], ⟨67, true, (99103/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (99103/1000000)⟩, ⟨16, true, (128053/1000000)⟩, ⟨267, true, (133277/1000000)⟩, ⟨456, false, (537599/1000000)⟩, ⟨246, true, (237163/1000000)⟩, ⟨36, true, (155827/1000000)⟩, ⟨156, true, (155827/1000000)⟩, ⟨467, true, (4969/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (99103/1000000)⟩, ⟨16, true, (128053/1000000)⟩, ⟨267, true, (133277/1000000)⟩, ⟨456, false, (537599/1000000)⟩, ⟨246, true, (237163/1000000)⟩, ⟨36, true, (155827/1000000)⟩, ⟨156, true, (155827/1000000)⟩, ⟨467, true, (4969/50000)⟩, ⟨259, true, (201673/500000)⟩, ⟨239, true, (404069/1000000)⟩, ⟨123, true, (35493/100000)⟩, ⟨59, true, (173623/500000)⟩, ⟨45, true, (161321/500000)⟩, ⟨679, true, (106497/1000000)⟩, ⟨469, true, (22721/125000)⟩, ⟨369, true, (142139/1000000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 19, 22, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 34, 7, 37, 56, 55, 53], ⟨27, true, (59809/500000)⟩⟩, ⟨.polynomial 22, [6, 2, 39], ⟨13, true, (4711/12500)⟩⟩, ⟨.polynomial 0, [52, 3, 8], ⟨15, true, (4711/12500)⟩⟩, ⟨.polynomial 0, [30, 53, 4], ⟨156, false, (438937/1000000)⟩⟩, ⟨.polynomial 23, [5, 4, 36], ⟨17, true, (80039/250000)⟩⟩, ⟨.polynomial 25, [9, 47, 19], ⟨249, true, (511931/1000000)⟩⟩, ⟨.polynomial 26, [8, 48, 19], ⟨279, true, (166387/500000)⟩⟩, ⟨.polynomial 27, [44, 14, 41], ⟨456, true, (14269/50000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (14269/50000)⟩, ⟨279, true, (166387/500000)⟩, ⟨249, true, (511931/1000000)⟩, ⟨17, true, (80039/250000)⟩, ⟨156, false, (438937/1000000)⟩, ⟨15, true, (4711/12500)⟩, ⟨13, true, (4711/12500)⟩, ⟨27, true, (59809/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [59, 9, 6, 58, 35], ⟨36, true, (77937/500000)⟩⟩, ⟨.polynomial 29, [7, 45, 4, 50, 37], ⟨137, true, (234401/1000000)⟩⟩, ⟨.polynomial 30, [7, 48, 11, 49, 40], ⟨156, true, (77937/500000)⟩⟩, ⟨.polynomial 4, [50, 42, 49, 46, 7], ⟨139, true, (16491/125000)⟩⟩, ⟨.polynomial 31, [27, 67, 54, 63, 21, 62, 38], ⟨236, true, (168977/1000000)⟩⟩, ⟨.polynomial 6, [51, 24, 44, 64, 1, 63, 40], ⟨369, true, (142157/1000000)⟩⟩, ⟨.polynomial 32, [26, 56, 6, 66, 64, 8, 36], ⟨46, true, (138323/1000000)⟩⟩, ⟨.polynomial 10, [70, 53, 65, 25, 68, 54, 45], ⟨256, true, (74561/500000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (74561/500000)⟩, ⟨46, true, (138323/1000000)⟩, ⟨369, true, (142157/1000000)⟩, ⟨236, true, (168977/1000000)⟩, ⟨139, true, (16491/125000)⟩, ⟨156, true, (77937/500000)⟩, ⟨137, true, (234401/1000000)⟩, ⟨36, true, (77937/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [20, 4, 58, 57, 10, 54, 41], ⟨469, true, (181801/1000000)⟩⟩, ⟨.polynomial 11, [1, 5, 59, 56, 25, 55, 42], ⟨569, true, (161281/1000000)⟩⟩, ⟨.polynomial 34, [20, 6, 11, 56, 60, 8, 43], ⟨679, true, (53281/500000)⟩⟩, ⟨.polynomial 12, [70, 55, 16, 38, 17, 56, 40], ⟨47, true, (136689/1000000)⟩⟩, ⟨.polynomial 13, [11, 21, 58], ⟨13, true, (376927/1000000)⟩⟩, ⟨.polynomial 14, [1, 70, 58], ⟨45, true, (322689/1000000)⟩⟩, ⟨.polynomial 35, [72, 23, 11], ⟨15, true, (376927/1000000)⟩⟩, ⟨.polynomial 15, [73, 70, 5], ⟨59, true, (347281/1000000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (347281/1000000)⟩, ⟨15, true, (376927/1000000)⟩, ⟨45, true, (322689/1000000)⟩, ⟨13, true, (376927/1000000)⟩, ⟨47, true, (136689/1000000)⟩, ⟨679, true, (53281/500000)⟩, ⟨569, true, (161281/1000000)⟩, ⟨469, true, (181801/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [11, 67, 62], ⟨123, true, (354977/1000000)⟩⟩, ⟨.polynomial 17, [12, 67, 11], ⟨239, true, (202067/500000)⟩⟩, ⟨.polynomial 19, [10, 68, 8], ⟨259, true, (403403/1000000)⟩⟩, ⟨.polynomial 36, [29, 69, 8], ⟨279, true, (332839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [58, 66, 29, 19, 8, 47, 64], ⟨467, true, (99387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [59, 67, 30, 20, 6, 68], ⟨156, true, (155881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [57, 0, 31, 80, 81, 9], ⟨36, true, (155881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 1, 32, 81, 87, 47, 76], ⟨246, true, (118587/500000)⟩⟩]
def state30 : List Endpoint := [⟨246, true, (118587/500000)⟩, ⟨36, true, (155881/1000000)⟩, ⟨156, true, (155881/1000000)⟩, ⟨467, true, (99387/1000000)⟩, ⟨279, true, (332839/1000000)⟩, ⟨259, true, (403403/1000000)⟩, ⟨239, true, (202067/500000)⟩, ⟨123, true, (354977/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨246, true, (118587/500000)⟩, ⟨36, true, (155881/1000000)⟩, ⟨156, true, (155881/1000000)⟩, ⟨467, true, (99387/1000000)⟩, ⟨279, true, (332839/1000000)⟩, ⟨259, true, (403403/1000000)⟩, ⟨239, true, (202067/500000)⟩, ⟨123, true, (354977/1000000)⟩, ⟨59, true, (347281/1000000)⟩, ⟨45, true, (322689/1000000)⟩, ⟨13, true, (376927/1000000)⟩, ⟨679, true, (53281/500000)⟩, ⟨569, true, (161281/1000000)⟩, ⟨469, true, (181801/1000000)⟩, ⟨46, true, (138323/1000000)⟩, ⟨369, true, (142157/1000000)⟩, ⟨236, true, (168977/1000000)⟩, ⟨27, true, (59809/500000)⟩, ⟨16, true, (128053/1000000)⟩, ⟨247, true, (16749/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 31, 33, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,5, true⟩, [29, 2, 18, 50, 31, 22], ⟨456, false, (10751/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [29, 13, 49, 51, 18, 47, 5], ⟨267, true, (1333/10000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [28, 17, 46, 18, 56, 12, 51], ⟨16, true, (128067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [28, 42, 49, 22, 56, 17, 53], ⟨67, true, (24777/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 40, 7, 43, 60, 59, 57], ⟨27, true, (59811/500000)⟩⟩, ⟨.polynomial 22, [6, 2, 45], ⟨13, true, (94237/250000)⟩⟩, ⟨.polynomial 0, [56, 3, 8], ⟨15, true, (94237/250000)⟩⟩, ⟨.polynomial 0, [36, 57, 4], ⟨156, false, (438923/1000000)⟩⟩]
def state31 : List Endpoint := [⟨156, false, (438923/1000000)⟩, ⟨15, true, (94237/250000)⟩, ⟨13, true, (94237/250000)⟩, ⟨27, true, (59811/500000)⟩, ⟨67, true, (24777/250000)⟩, ⟨16, true, (128067/1000000)⟩, ⟨267, true, (1333/10000)⟩, ⟨456, false, (10751/20000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [5, 4, 42], ⟨17, true, (12807/40000)⟩⟩, ⟨.polynomial 25, [9, 53, 22], ⟨249, true, (20479/40000)⟩⟩, ⟨.polynomial 26, [8, 54, 21], ⟨279, true, (166431/500000)⟩⟩, ⟨.polynomial 27, [50, 14, 47], ⟨456, true, (285387/1000000)⟩⟩, ⟨.polynomial 28, [63, 9, 6, 62, 41], ⟨36, true, (31179/200000)⟩⟩, ⟨.polynomial 29, [7, 51, 4, 56, 43], ⟨137, true, (11721/50000)⟩⟩, ⟨.polynomial 30, [7, 54, 11, 55, 46], ⟨156, true, (31179/200000)⟩⟩, ⟨.polynomial 4, [56, 48, 55, 52, 7], ⟨139, true, (32983/250000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (32983/250000)⟩, ⟨156, true, (31179/200000)⟩, ⟨137, true, (11721/50000)⟩, ⟨36, true, (31179/200000)⟩, ⟨456, true, (285387/1000000)⟩, ⟨279, true, (166431/500000)⟩, ⟨249, true, (20479/40000)⟩, ⟨17, true, (12807/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [31, 71, 60, 67, 22, 66, 44], ⟨236, true, (16899/100000)⟩⟩, ⟨.polynomial 6, [57, 25, 50, 68, 1, 67, 46], ⟨369, true, (142163/1000000)⟩⟩, ⟨.polynomial 32, [27, 62, 6, 70, 68, 8, 42], ⟨46, true, (27667/200000)⟩⟩, ⟨.polynomial 10, [74, 59, 69, 26, 72, 60, 51], ⟨256, true, (18641/125000)⟩⟩, ⟨.polynomial 11, [0, 4, 64, 61, 25, 60, 47], ⟨569, true, (161291/1000000)⟩⟩, ⟨.polynomial 34, [19, 5, 10, 61, 65, 7, 48], ⟨679, true, (106583/1000000)⟩⟩, ⟨.polynomial 12, [73, 60, 15, 43, 16, 61, 45], ⟨47, true, (2136/15625)⟩⟩, ⟨.polynomial 13, [10, 20, 63], ⟨13, true, (188481/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (188481/500000)⟩, ⟨47, true, (2136/15625)⟩, ⟨679, true, (106583/1000000)⟩, ⟨569, true, (161291/1000000)⟩, ⟨256, true, (18641/125000)⟩, ⟨46, true, (27667/200000)⟩, ⟨369, true, (142163/1000000)⟩, ⟨236, true, (16899/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨13, true, (188481/500000)⟩, ⟨47, true, (2136/15625)⟩, ⟨679, true, (106583/1000000)⟩, ⟨569, true, (161291/1000000)⟩, ⟨256, true, (18641/125000)⟩, ⟨46, true, (27667/200000)⟩, ⟨369, true, (142163/1000000)⟩, ⟨236, true, (16899/100000)⟩, ⟨156, true, (31179/200000)⟩, ⟨36, true, (31179/200000)⟩, ⟨27, true, (59811/500000)⟩, ⟨16, true, (128067/1000000)⟩, ⟨267, true, (1333/10000)⟩, ⟨247, true, (16749/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 19, 21, 22, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [43, 11, 8], ⟨15, true, (188481/500000)⟩⟩, ⟨.polynomial 15, [44, 42, 4], ⟨59, true, (347291/1000000)⟩⟩, ⟨.polynomial 16, [9, 40, 35], ⟨123, true, (35499/100000)⟩⟩, ⟨.polynomial 17, [10, 40, 9], ⟨239, true, (404153/1000000)⟩⟩, ⟨.polynomial 19, [8, 41, 7], ⟨259, true, (403419/1000000)⟩⟩, ⟨.polynomial 36, [17, 42, 7], ⟨279, true, (332883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [31, 39, 17, 15, 7, 21, 37], ⟨467, true, (99389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [32, 40, 18, 16, 6, 41], ⟨156, true, (155897/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (155897/1000000)⟩, ⟨467, true, (99389/1000000)⟩, ⟨279, true, (332883/1000000)⟩, ⟨259, true, (403419/1000000)⟩, ⟨239, true, (404153/1000000)⟩, ⟨123, true, (35499/100000)⟩, ⟨59, true, (347291/1000000)⟩, ⟨15, true, (188481/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [30, 0, 19, 51, 52, 8], ⟨36, true, (155897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,5, true⟩, [31, 1, 20, 52, 33, 25], ⟨456, false, (107507/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [31, 13, 51, 53, 20, 49, 4], ⟨267, true, (33327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 17, 48, 18, 57, 11, 53], ⟨16, true, (128071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [30, 44, 51, 25, 57, 17, 55], ⟨67, true, (9911/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 42, 6, 45, 61, 60, 58], ⟨27, true, (119623/1000000)⟩⟩, ⟨.polynomial 22, [5, 2, 47], ⟨13, true, (47121/125000)⟩⟩, ⟨.polynomial 0, [58, 3, 7], ⟨15, true, (47121/125000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (47121/125000)⟩, ⟨13, true, (47121/125000)⟩, ⟨27, true, (119623/1000000)⟩, ⟨67, true, (9911/100000)⟩, ⟨16, true, (128071/1000000)⟩, ⟨267, true, (33327/250000)⟩, ⟨456, false, (107507/200000)⟩, ⟨36, true, (155897/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [38, 59, 4], ⟨156, false, (438919/1000000)⟩⟩, ⟨.polynomial 23, [5, 4, 44], ⟨17, true, (320181/1000000)⟩⟩, ⟨.polynomial 26, [7, 55, 20], ⟨279, true, (332891/1000000)⟩⟩, ⟨.polynomial 28, [63, 7, 4, 62, 41], ⟨36, true, (155901/1000000)⟩⟩, ⟨.polynomial 29, [5, 51, 2, 56, 43], ⟨137, true, (117213/500000)⟩⟩, ⟨.polynomial 30, [5, 54, 9, 55, 46], ⟨156, true, (155901/1000000)⟩⟩, ⟨.polynomial 4, [56, 48, 55, 52, 5], ⟨139, true, (65967/500000)⟩⟩, ⟨.polynomial 31, [29, 70, 60, 67, 19, 66, 44], ⟨236, true, (33799/200000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (33799/200000)⟩, ⟨139, true, (65967/500000)⟩, ⟨156, true, (155901/1000000)⟩, ⟨137, true, (117213/500000)⟩, ⟨36, true, (155901/1000000)⟩, ⟨279, true, (332891/1000000)⟩, ⟨17, true, (320181/1000000)⟩, ⟨156, false, (438919/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 6, [57, 22, 50, 68, 1, 67, 46], ⟨369, true, (35541/250000)⟩⟩, ⟨.polynomial 10, [72, 58, 68, 22, 70, 59, 50], ⟨256, true, (14913/100000)⟩⟩, ⟨.polynomial 11, [0, 3, 63, 60, 21, 59, 46], ⟨569, true, (80647/500000)⟩⟩, ⟨.polynomial 34, [16, 4, 8, 60, 64, 6, 47], ⟨679, true, (10659/100000)⟩⟩, ⟨.polynomial 13, [8, 16, 61], ⟨13, true, (94243/250000)⟩⟩, ⟨.polynomial 35, [72, 17, 7], ⟨15, true, (94243/250000)⟩⟩, ⟨.polynomial 15, [73, 71, 3], ⟨59, true, (173647/500000)⟩⟩, ⟨.polynomial 16, [7, 69, 64], ⟨123, true, (70999/200000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (70999/200000)⟩, ⟨59, true, (173647/500000)⟩, ⟨15, true, (94243/250000)⟩, ⟨13, true, (94243/250000)⟩, ⟨679, true, (10659/100000)⟩, ⟨569, true, (80647/500000)⟩, ⟨256, true, (14913/100000)⟩, ⟨369, true, (35541/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨123, true, (70999/200000)⟩, ⟨59, true, (173647/500000)⟩, ⟨15, true, (94243/250000)⟩, ⟨13, true, (94243/250000)⟩, ⟨679, true, (10659/100000)⟩, ⟨569, true, (80647/500000)⟩, ⟨256, true, (14913/100000)⟩, ⟨369, true, (35541/250000)⟩, ⟨236, true, (33799/200000)⟩, ⟨139, true, (65967/500000)⟩, ⟨36, true, (155901/1000000)⟩, ⟨27, true, (119623/1000000)⟩, ⟨67, true, (9911/100000)⟩, ⟨16, true, (128071/1000000)⟩, ⟨267, true, (33327/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18, 19, 20, 21, 46, 47, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [8, 34, 7], ⟨239, true, (404159/1000000)⟩⟩, ⟨.polynomial 19, [7, 35, 6], ⟨259, true, (12607/31250)⟩⟩, ⟨.polynomial 36, [16, 36, 6], ⟨279, true, (166449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [26, 33, 16, 13, 5, 34], ⟨156, true, (77951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [25, 0, 17, 44, 45, 7], ⟨36, true, (77951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [25, 10, 43, 45, 16, 41, 2], ⟨267, true, (13331/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [24, 13, 40, 14, 49, 9, 45], ⟨16, true, (16009/125000)⟩⟩, ⟨.polynomial 22, [2, 0, 37], ⟨13, true, (188487/500000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (188487/500000)⟩, ⟨16, true, (16009/125000)⟩, ⟨267, true, (13331/100000)⟩, ⟨36, true, (77951/500000)⟩, ⟨156, true, (77951/500000)⟩, ⟨279, true, (166449/500000)⟩, ⟨259, true, (12607/31250)⟩, ⟨239, true, (404159/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [48, 1, 4], ⟨15, true, (188487/500000)⟩⟩, ⟨.polynomial 23, [2, 21, 34], ⟨17, true, (160091/500000)⟩⟩, ⟨.polynomial 26, [4, 44, 14], ⟨279, true, (3329/10000)⟩⟩, ⟨.polynomial 28, [52, 4, 3, 51, 32], ⟨36, true, (155903/1000000)⟩⟩, ⟨.polynomial 29, [4, 40, 2, 45, 34], ⟨137, true, (58607/250000)⟩⟩, ⟨.polynomial 31, [20, 57, 47, 54, 12, 53, 33], ⟨236, true, (42249/250000)⟩⟩, ⟨.polynomial 6, [44, 15, 38, 55, 23, 54, 35], ⟨369, true, (28433/200000)⟩⟩, ⟨.polynomial 10, [59, 45, 55, 15, 57, 46, 38], ⟨256, true, (149131/1000000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (149131/1000000)⟩, ⟨369, true, (28433/200000)⟩, ⟨236, true, (42249/250000)⟩, ⟨137, true, (58607/250000)⟩, ⟨36, true, (155903/1000000)⟩, ⟨279, true, (3329/10000)⟩, ⟨17, true, (160091/500000)⟩, ⟨15, true, (188487/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 11, [0, 25, 50, 47, 14, 46, 35], ⟨569, true, (32259/200000)⟩⟩, ⟨.polynomial 34, [11, 26, 6, 47, 51, 4, 36], ⟨679, true, (3331/31250)⟩⟩, ⟨.polynomial 12, [59, 46, 9, 34, 10, 47, 35], ⟨47, true, (136709/1000000)⟩⟩, ⟨.polynomial 13, [7, 12, 49], ⟨13, true, (15079/40000)⟩⟩, ⟨.polynomial 15, [60, 58, 3], ⟨59, true, (69459/200000)⟩⟩, ⟨.polynomial 16, [7, 56, 51], ⟨123, true, (88749/250000)⟩⟩, ⟨.polynomial 17, [8, 56, 7], ⟨239, true, (404161/1000000)⟩⟩, ⟨.polynomial 19, [7, 57, 6], ⟨259, true, (201713/500000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (201713/500000)⟩, ⟨239, true, (404161/1000000)⟩, ⟨123, true, (88749/250000)⟩, ⟨59, true, (69459/200000)⟩, ⟨13, true, (15079/40000)⟩, ⟨47, true, (136709/1000000)⟩, ⟨679, true, (3331/31250)⟩, ⟨569, true, (32259/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨259, true, (201713/500000)⟩, ⟨239, true, (404161/1000000)⟩, ⟨123, true, (88749/250000)⟩, ⟨59, true, (69459/200000)⟩, ⟨13, true, (15079/40000)⟩, ⟨47, true, (136709/1000000)⟩, ⟨679, true, (3331/31250)⟩, ⟨369, true, (28433/200000)⟩, ⟨236, true, (42249/250000)⟩, ⟨36, true, (155903/1000000)⟩, ⟨17, true, (160091/500000)⟩, ⟨16, true, (16009/125000)⟩, ⟨267, true, (13331/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨239, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 17, 18, 39, 40, 42, 47, 50, 51, 52, 53, 54, 56, 58, 60, 61, 63, 64, 67, 69] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [12, 23, 6], ⟨279, true, (166451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [17, 22, 12, 10, 6, 15, 20], ⟨467, true, (9939/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [17, 9, 25, 10, 30, 6, 28], ⟨16, true, (128073/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (128073/1000000)⟩, ⟨467, true, (9939/100000)⟩, ⟨279, true, (166451/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-15079/40000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-69459/200000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-404161/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-88749/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-201713/500000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-128073/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-160091/500000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-9939/100000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-166451/500000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor22 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (15079/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((15079/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (69459/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((69459/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (404161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((404161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (88749/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((88749/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (201713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((201713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (128073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((128073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (160091/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((160091/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (9939/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((9939/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (166451/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((166451/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((25677/200000),(59283/250000)), ((25067/200000),(40319/125000)), ((342639/500000),(210577/250000)), ((85061/200000),(718141/1000000)), ((342639/500000),(210577/250000)), ((74813/100000),(870391/1000000)), ((21777/100000),(297853/1000000)), ((45861/100000),(540393/1000000)), ((13009/25000),(863669/1000000)), ((140477/250000),(874009/1000000)), ((845969/1000000),1), ((25677/200000),(422643/1000000)), ((25067/200000),(80937/250000)), ((442161/500000),1)]

def box0 : Box := [((31/251),(279/625)), ((31/251),(117869/250000)), ((529671/1000000),(220/251)), ((23343/55000),(429617/500000)), ((529671/1000000),(220/251)), ((569789/1000000),(220/251)), ((85043/500000),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(473069/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(279/625)⟩, ⟨1,12,false,(480263/1000000)⟩, ⟨2,1,false,(236167/500000)⟩, ⟨3,1,false,(117869/250000)⟩, ⟨4,12,false,(473069/1000000)⟩, ⟨5,3,false,(429617/500000)⟩, ⟨6,6,true,(85043/500000)⟩, ⟨7,5,true,(569789/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(13131/40000)), ((31/251),(117869/250000)), ((529671/1000000),(220/251)), ((23343/55000),(429617/500000)), ((529671/1000000),(220/251)), ((569789/1000000),(220/251)), ((43301/200000),(208637/500000)), ((88279/250000),(37519/62500)), ((456407/1000000),(220/251)), ((133843/250000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(473069/1000000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(37519/62500)⟩, ⟨8,8,true,(85043/200000)⟩, ⟨9,9,true,(247397/500000)⟩, ⟨10,9,true,(133843/250000)⟩, ⟨11,8,true,(86791/200000)⟩, ⟨12,6,true,(43301/200000)⟩, ⟨13,8,true,(456407/1000000)⟩, ⟨14,0,false,(13131/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(13131/40000)), ((31/251),(117869/250000)), ((11861/20000),(174719/200000)), ((23343/55000),(429617/500000)), ((11861/20000),(174719/200000)), ((569789/1000000),(175203/200000)), ((43301/200000),(185347/500000)), ((89223/200000),(37519/62500)), ((456407/1000000),(220/251)), ((133843/250000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((61793/500000),(473069/1000000)), ((732679/1000000),1)]
def cutGroup2 : List Cut := [⟨14,4,true,(11861/20000)⟩, ⟨14,6,false,(185347/500000)⟩, ⟨14,7,true,(89223/200000)⟩, ⟨15,2,true,(11861/20000)⟩, ⟨16,2,false,(174719/200000)⟩, ⟨17,4,false,(174719/200000)⟩, ⟨18,5,false,(175203/200000)⟩, ⟨19,12,true,(61793/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61999/500000),(13131/40000)), ((123667/1000000),(117869/250000)), ((11861/20000),(174719/200000)), ((53057/125000),(828811/1000000)), ((11861/20000),(174719/200000)), ((164581/250000),(175203/200000)), ((43301/200000),(185347/500000)), ((89223/200000),(37519/62500)), ((115879/250000),(220/251)), ((133843/250000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((123667/1000000),(473069/1000000)), ((732679/1000000),1)]
def cutGroup3 : List Cut := [⟨20,1,true,(61793/500000)⟩, ⟨21,5,true,(164581/250000)⟩, ⟨22,8,true,(115879/250000)⟩, ⟨23,3,true,(53057/125000)⟩, ⟨24,3,false,(828811/1000000)⟩, ⟨25,0,true,(61999/500000)⟩, ⟨26,1,true,(123667/1000000)⟩, ⟨27,12,true,(123667/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61999/500000),(13131/40000)), ((123667/1000000),(117089/250000)), ((11861/20000),(54253/62500)), ((53057/125000),(764009/1000000)), ((11861/20000),(174719/200000)), ((164581/250000),(875989/1000000)), ((43301/200000),(185347/500000)), ((89223/200000),(37519/62500)), ((115879/250000),(220/251)), ((133843/250000),(220/251)), ((191537/250000),1), ((124011/1000000),(31657/55000)), ((123667/1000000),(470169/1000000)), ((732679/1000000),1)]
def cutGroup4 : List Cut := [⟨28,11,true,(124011/1000000)⟩, ⟨2,1,false,(234717/500000)⟩, ⟨3,1,false,(117089/250000)⟩, ⟨4,12,false,(470169/1000000)⟩, ⟨29,2,false,(54253/62500)⟩, ⟨29,10,true,(191537/250000)⟩, ⟨5,3,false,(764009/1000000)⟩, ⟨30,5,false,(875989/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61999/500000),(13131/40000)), ((123667/1000000),(117089/250000)), ((164383/250000),(54253/62500)), ((53057/125000),(764009/1000000)), ((11861/20000),(174719/200000)), ((147419/200000),(875989/1000000)), ((43301/200000),(79953/250000)), ((89223/200000),(550367/1000000)), ((19107/40000),(220/251)), ((139017/250000),(220/251)), ((191537/250000),1), ((124011/1000000),(31657/55000)), ((123667/1000000),(470169/1000000)), ((203287/250000),1)]
def cutGroup5 : List Cut := [⟨30,13,true,(203287/250000)⟩, ⟨7,2,true,(164383/250000)⟩, ⟨7,5,true,(147419/200000)⟩, ⟨7,6,false,(79953/250000)⟩, ⟨7,7,false,(550367/1000000)⟩, ⟨9,9,true,(138681/250000)⟩, ⟨10,9,true,(139017/250000)⟩, ⟨11,8,true,(19107/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61999/500000),(130251/500000)), ((123667/1000000),(376711/1000000)), ((165819/250000),(54253/62500)), ((53057/125000),(764009/1000000)), ((165819/250000),(174719/200000)), ((147419/200000),(875989/1000000)), ((216667/1000000),(159517/500000)), ((223859/500000),(550367/1000000)), ((19107/40000),(220/251)), ((139017/250000),(220/251)), ((191537/250000),1), ((124011/1000000),(31657/55000)), ((123667/1000000),(2839/8000)), ((203287/250000),1)]
def cutGroup6 : List Cut := [⟨12,1,false,(376711/1000000)⟩, ⟨12,6,true,(216667/1000000)⟩, ⟨12,12,false,(2839/8000)⟩, ⟨14,0,false,(130251/500000)⟩, ⟨14,4,true,(165819/250000)⟩, ⟨14,6,false,(159517/500000)⟩, ⟨14,7,true,(223859/500000)⟩, ⟨15,2,true,(165819/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15617/125000),(130251/500000)), ((123667/1000000),(376711/1000000)), ((165819/250000),(854477/1000000)), ((26531/62500),(764009/1000000)), ((165819/250000),(854477/1000000)), ((147419/200000),(109093/125000)), ((216667/1000000),(159517/500000)), ((223859/500000),(550367/1000000)), ((19107/40000),(220/251)), ((139017/250000),(220/251)), ((191537/250000),1), ((15617/125000),(487819/1000000)), ((123667/1000000),(2839/8000)), ((203287/250000),1)]
def cutGroup7 : List Cut := [⟨15,4,false,(54253/62500)⟩, ⟨31,3,true,(26531/62500)⟩, ⟨32,0,true,(15617/125000)⟩, ⟨33,11,true,(15617/125000)⟩, ⟨16,2,false,(854477/1000000)⟩, ⟨16,11,false,(487819/1000000)⟩, ⟨17,4,false,(854477/1000000)⟩, ⟨18,5,false,(109093/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127377/1000000),(130251/500000)), ((12477/100000),(376711/1000000)), ((165819/250000),(854477/1000000)), ((424833/1000000),(185987/250000)), ((165819/250000),(854477/1000000)), ((147419/200000),(109093/125000)), ((216667/1000000),(159517/500000)), ((223859/500000),(550367/1000000)), ((19107/40000),(220/251)), ((139017/250000),(220/251)), ((191537/250000),1), ((15931/125000),(487819/1000000)), ((12477/100000),(2839/8000)), ((203287/250000),1)]
def cutGroup8 : List Cut := [⟨19,12,true,(124363/1000000)⟩, ⟨20,1,true,(124363/1000000)⟩, ⟨23,3,true,(424833/1000000)⟩, ⟨24,3,false,(185987/250000)⟩, ⟨25,0,true,(127377/1000000)⟩, ⟨26,1,true,(12477/100000)⟩, ⟨27,12,true,(12477/100000)⟩, ⟨28,11,true,(15931/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127377/1000000),(130251/500000)), ((12477/100000),(376711/1000000)), ((663913/1000000),(849149/1000000)), ((424833/1000000),(718141/1000000)), ((165819/250000),(854477/1000000)), ((74813/100000),(109069/125000)), ((216667/1000000),(159517/500000)), ((223859/500000),(550367/1000000)), ((19107/40000),(220/251)), ((139017/250000),(220/251)), ((845969/1000000),1), ((15931/125000),(233879/500000)), ((12477/100000),(2839/8000)), ((442161/500000),1)]
def cutGroup9 : List Cut := [⟨29,2,false,(849149/1000000)⟩, ⟨29,10,true,(845969/1000000)⟩, ⟨29,11,false,(233879/500000)⟩, ⟨5,3,false,(718141/1000000)⟩, ⟨30,5,false,(109069/125000)⟩, ⟨30,13,true,(442161/500000)⟩, ⟨7,2,true,(663913/1000000)⟩, ⟨7,5,true,(74813/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127377/1000000),(130251/500000)), ((12477/100000),(40319/125000)), ((663913/1000000),(849149/1000000)), ((424833/1000000),(718141/1000000)), ((165819/250000),(854477/1000000)), ((74813/100000),(109069/125000)), ((21777/100000),(38357/125000)), ((223859/500000),(540393/1000000)), ((13009/25000),(863669/1000000)), ((140477/250000),(874009/1000000)), ((845969/1000000),1), ((15931/125000),(233879/500000)), ((12477/100000),(2839/8000)), ((442161/500000),1)]
def cutGroup10 : List Cut := [⟨7,6,false,(38357/125000)⟩, ⟨7,7,false,(540393/1000000)⟩, ⟨34,8,false,(863669/1000000)⟩, ⟨35,9,false,(874009/1000000)⟩, ⟨10,9,true,(140477/250000)⟩, ⟨11,8,true,(13009/25000)⟩, ⟨12,1,false,(40319/125000)⟩, ⟨12,6,true,(21777/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((127377/1000000),(59283/250000)), ((12477/100000),(40319/125000)), ((342639/500000),(849149/1000000)), ((425031/1000000),(718141/1000000)), ((342639/500000),(849149/1000000)), ((74813/100000),(109069/125000)), ((21777/100000),(297853/1000000)), ((45861/100000),(540393/1000000)), ((13009/25000),(863669/1000000)), ((140477/250000),(874009/1000000)), ((845969/1000000),1), ((15931/125000),(233879/500000)), ((12477/100000),(80937/250000)), ((442161/500000),1)]
def cutGroup11 : List Cut := [⟨12,12,false,(80937/250000)⟩, ⟨14,0,false,(59283/250000)⟩, ⟨14,4,true,(342639/500000)⟩, ⟨14,6,false,(297853/1000000)⟩, ⟨14,7,true,(45861/100000)⟩, ⟨15,2,true,(342639/500000)⟩, ⟨15,4,false,(849149/1000000)⟩, ⟨31,3,true,(425031/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((25677/200000),(59283/250000)), ((25067/200000),(40319/125000)), ((342639/500000),(210577/250000)), ((425031/1000000),(718141/1000000)), ((342639/500000),(210577/250000)), ((74813/100000),(870391/1000000)), ((21777/100000),(297853/1000000)), ((45861/100000),(540393/1000000)), ((13009/25000),(863669/1000000)), ((140477/250000),(874009/1000000)), ((845969/1000000),1), ((25677/200000),(422643/1000000)), ((25067/200000),(80937/250000)), ((442161/500000),1)]
def cutGroup12 : List Cut := [⟨32,0,true,(25677/200000)⟩, ⟨33,11,true,(25677/200000)⟩, ⟨16,2,false,(210577/250000)⟩, ⟨16,11,false,(422643/1000000)⟩, ⟨17,4,false,(210577/250000)⟩, ⟨18,5,false,(870391/1000000)⟩, ⟨19,12,true,(25067/200000)⟩, ⟨20,1,true,(25067/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨23,3,true,(85061/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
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
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  exact coordinate_bounds p hbox hs hstate41


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,8,7) false, Bracket.fact (7,0,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21622240953/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    apply Bracket.fact_intro (0,5,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
            [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((943106519/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-132108514299/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-22521101237/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-32646033351/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-69309466653/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((19373328137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-8427745923/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5144228879/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-48643050297/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13082577481/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-43470162853/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-15497/40000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-40019173251/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((47757793/1562500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,7,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4463304211/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,1,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-221633963979/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-148768622081/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2213461333/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((471830317/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-5871709581/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  let tb22 := (Bracket.fact (7,0,5) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .central true, .hull 3, .hull 4, false, false⟩]) ht21 (by rfl)
  have hf22 : SFact.Holds W (Bracket.fact (5,8,7) false) := by
    apply Bracket.fact_intro (5,8,7) false
    change sarea (W 5) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,8,7) true) :: tb22
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,7) true hp,ht22⟩
    have hl := p.domain.triangle_checked (t := (4,5,8)) (sg := true) (ps := [7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
          [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((229024211461/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb23 := (Bracket.fact (5,8,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨158, false, (38694308573/50000000000)⟩, ⟨156, false, (15418034401/40000000000)⟩, ⟨149, false, (3563839481/10000000000)⟩, ⟨145, false, (5237880801/10000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨249, false, (174933/200000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨236, false, (387447190389/1000000000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨14, false, (371003/500000)⟩, ⟨36, false, (385277491869/1000000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨34, false, (160572432193/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (98603662893/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨356, true, (15497/40000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4762119199/10000000000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (54424515659/100000000000)⟩, ⟨249, true, (29911163681/50000000000)⟩, ⟨246, true, (69309466653/250000000000)⟩, ⟨124, true, (3220010753/5000000000)⟩, ⟨245, true, (76047476601/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (8317488543/50000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (5564001723/50000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (122866074567/250000000000)⟩, ⟨14, true, (255499/500000)⟩, ⟨45, true, (89427567807/250000000000)⟩, ⟨38, true, (21721946013/200000000000)⟩, ⟨36, true, (50853559131/250000000000)⟩, ⟨35, true, (342639/500000)⟩, ⟨34, true, (4148221797/12500000000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (38694308573/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((38694308573/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (15418034401/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((15418034401/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (3563839481/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((3563839481/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (5237880801/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((5237880801/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (210577/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((210577/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (174933/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((174933/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (127303688477/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((127303688477/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (716973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((716973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (387447190389/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((387447190389/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (624046846443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((624046846443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (716973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((716973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (124984884279/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((124984884279/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (78124698731/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((78124698731/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (371003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((371003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (385277491869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((385277491869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (78124698731/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((78124698731/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (160572432193/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((160572432193/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (98603662893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-98603662893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (15497/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-15497/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (342639/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-342639/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4762119199/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4762119199/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (39423/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-39423/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (11083649787/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-11083649787/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (54424515659/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-54424515659/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (29911163681/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-29911163681/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (69309466653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-69309466653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (3220010753/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-3220010753/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (76047476601/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-76047476601/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (8317488543/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-8317488543/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (5564001723/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-5564001723/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (122866074567/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-122866074567/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (255499/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-255499/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (89427567807/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-89427567807/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (21721946013/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-21721946013/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (50853559131/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-50853559131/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (342639/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-342639/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4148221797/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4148221797/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (11083649787/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11083649787/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (39444656411/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-39444656411/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportQuad (4,1,9,5) [7] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,1,9,5) [7] false 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 44, 26], ⟨13, true, (203847/500000)⟩⟩, ⟨.polynomial 1, [46, 45, 21], ⟨15, true, (401487/1000000)⟩⟩, ⟨.polynomial 2, [44, 36, 28], ⟨123, true, (352349/1000000)⟩⟩, ⟨.polynomial 3, [45, 35, 28], ⟨239, true, (352349/1000000)⟩⟩, ⟨.polynomial 4, [52, 48, 51, 49, 16], ⟨46, true, (69863/500000)⟩⟩, ⟨.polynomial 5, [56, 34, 54, 36, 21], ⟨358, true, (125889/1000000)⟩⟩, ⟨.polynomial 6, [46, 28, 45, 29, 9], ⟨247, true, (84177/500000)⟩⟩, ⟨.polynomial 7, [43, 30, 42, 31, 13], ⟨157, true, (60141/500000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (60141/500000)⟩, ⟨247, true, (84177/500000)⟩, ⟨358, true, (125889/1000000)⟩, ⟨46, true, (69863/500000)⟩, ⟨239, true, (352349/1000000)⟩, ⟨123, true, (352349/1000000)⟩, ⟨15, true, (401487/1000000)⟩, ⟨13, true, (203847/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [36, 25, 34, 27, 9], ⟨139, true, (187779/1000000)⟩⟩, ⟨.polynomial 9, [35, 55, 26, 61, 0, 4, 22], ⟨369, true, (17319/125000)⟩⟩, ⟨.polynomial 10, [0, 66, 42, 61, 6, 55, 21], ⟨236, true, (198143/1000000)⟩⟩, ⟨.polynomial 10, [1, 67, 43, 62, 7, 56, 19], ⟨59, true, (319591/1000000)⟩⟩, ⟨.polynomial 11, [29, 68, 44, 10, 45, 57, 23], ⟨126, true, (105593/1000000)⟩⟩, ⟨.polynomial 12, [39, 1, 30, 64, 4, 58, 25], ⟨369, true, (88733/500000)⟩⟩, ⟨.polynomial 13, [65, 46, 41, 67, 59, 10, 28], ⟨259, true, (361921/1000000)⟩⟩, ⟨.polynomial 14, [71, 41, 60, 12, 69, 43, 30], ⟨256, true, (91873/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (91873/500000)⟩, ⟨259, true, (361921/1000000)⟩, ⟨369, true, (88733/500000)⟩, ⟨126, true, (105593/1000000)⟩, ⟨59, true, (319591/1000000)⟩, ⟨236, true, (198143/1000000)⟩, ⟨369, true, (17319/125000)⟩, ⟨139, true, (187779/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [70, 7, 48, 15, 69, 42, 25], ⟨69, true, (105259/1000000)⟩⟩, ⟨.polynomial 16, [55, 8, 49, 47, 54, 43, 26], ⟨469, true, (121771/500000)⟩⟩, ⟨.polynomial 17, [2, 9, 50, 46, 3, 44, 27], ⟨569, true, (211351/1000000)⟩⟩, ⟨.polynomial 18, [64, 2, 0], ⟨59, true, (40961/100000)⟩⟩, ⟨.polynomial 19, [9, 7, 46], ⟨123, true, (6199/15625)⟩⟩, ⟨.polynomial 20, [10, 53, 7], ⟨239, true, (468609/1000000)⟩⟩, ⟨.polynomial 21, [15, 57, 45], ⟨245, true, (177177/500000)⟩⟩, ⟨.polynomial 22, [7, 55, 4], ⟨259, true, (488097/1000000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (488097/1000000)⟩, ⟨245, true, (177177/500000)⟩, ⟨239, true, (468609/1000000)⟩, ⟨123, true, (6199/15625)⟩, ⟨59, true, (40961/100000)⟩, ⟨569, true, (211351/1000000)⟩, ⟨469, true, (121771/500000)⟩, ⟨69, true, (105259/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [47, 46, 16], ⟨145, true, (153141/500000)⟩⟩, ⟨.polynomial 24, [0], ⟨134, false, (346859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [32, 49, 61, 19, 62, 1], ⟨157, true, (31067/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 9, 59, 65, 82, 74, 70], ⟨16, true, (34361/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [31, 1, 50, 51, 5, 67], ⟨247, true, (8863/50000)⟩⟩, ⟨.polynomial 0, [79, 1, 55], ⟨13, true, (216929/500000)⟩⟩, ⟨.polynomial 1, [75, 2, 50], ⟨15, true, (427651/1000000)⟩⟩, ⟨.polynomial 25, [2, 66, 54], ⟨245, true, (18163/50000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (18163/50000)⟩, ⟨15, true, (427651/1000000)⟩, ⟨13, true, (216929/500000)⟩, ⟨247, true, (8863/50000)⟩, ⟨16, true, (34361/250000)⟩, ⟨157, true, (31067/250000)⟩, ⟨134, false, (346859/500000)⟩, ⟨145, true, (153141/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨245, true, (18163/50000)⟩, ⟨15, true, (427651/1000000)⟩, ⟨13, true, (216929/500000)⟩, ⟨16, true, (34361/250000)⟩, ⟨157, true, (31067/250000)⟩, ⟨134, false, (346859/500000)⟩, ⟨259, true, (488097/1000000)⟩, ⟨239, true, (468609/1000000)⟩, ⟨123, true, (6199/15625)⟩, ⟨59, true, (40961/100000)⟩, ⟨369, true, (88733/500000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨358, true, (125889/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨149, false, (3563839481/10000000000)⟩, ⟨145, false, (5237880801/10000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (54424515659/100000000000)⟩, ⟨124, true, (3220010753/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 18, 23, 26, 32, 34, 35, 36, 38, 39, 41, 42, 43, 44, 47, 49, 50, 51, 53, 54, 55, 58, 60, 61, 63, 64, 65, 67, 68, 71, 73, 75, 77, 83, 85, 86, 87, 88, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 26, [29, 28, 4], ⟨145, true, (77567/250000)⟩⟩, ⟨.polynomial 27, [43, 4, 3, 42, 23], ⟨36, true, (107629/500000)⟩⟩, ⟨.polynomial 28, [10, 14, 41, 33, 22], ⟨138, true, (158549/1000000)⟩⟩, ⟨.polynomial 29, [36, 0, 35, 34, 8], ⟨358, true, (31977/250000)⟩⟩, ⟨.polynomial 6, [4, 32, 42, 33, 19], ⟨247, true, (89421/500000)⟩⟩, ⟨.polynomial 7, [42, 34, 41, 4, 22], ⟨157, true, (2497/20000)⟩⟩, ⟨.polynomial 30, [7, 36, 9, 37, 29], ⟨156, true, (42867/200000)⟩⟩, ⟨.polynomial 10, [17, 53, 41, 49, 14, 48, 28], ⟨236, true, (113863/500000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (113863/500000)⟩, ⟨156, true, (42867/200000)⟩, ⟨157, true, (2497/20000)⟩, ⟨247, true, (89421/500000)⟩, ⟨358, true, (31977/250000)⟩, ⟨138, true, (158549/1000000)⟩, ⟨36, true, (107629/500000)⟩, ⟨145, true, (77567/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 11, [32, 54, 42, 9, 43, 49, 29], ⟨126, true, (109487/1000000)⟩⟩, ⟨.polynomial 12, [39, 18, 33, 51, 20, 50, 31], ⟨369, true, (190861/1000000)⟩⟩, ⟨.polynomial 14, [56, 40, 51, 18, 54, 41, 33], ⟨256, true, (190351/1000000)⟩⟩, ⟨.polynomial 15, [55, 22, 45, 13, 54, 41, 30], ⟨69, true, (54579/500000)⟩⟩, ⟨.polynomial 17, [1, 23, 46, 43, 18, 42, 31], ⟨569, true, (116071/500000)⟩⟩, ⟨.polynomial 31, [11, 16, 43], ⟨13, true, (222851/500000)⟩⟩, ⟨.polynomial 32, [55, 17, 7], ⟨15, true, (444779/1000000)⟩⟩, ⟨.polynomial 18, [56, 3, 2], ⟨59, true, (4343/10000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (4343/10000)⟩, ⟨15, true, (444779/1000000)⟩, ⟨13, true, (222851/500000)⟩, ⟨569, true, (116071/500000)⟩, ⟨69, true, (54579/500000)⟩, ⟨256, true, (190351/1000000)⟩, ⟨369, true, (190861/1000000)⟩, ⟨126, true, (109487/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 19, [8, 7, 46], ⟨123, true, (430213/1000000)⟩⟩, ⟨.polynomial 20, [9, 51, 7], ⟨239, true, (511587/1000000)⟩⟩, ⟨.polynomial 21, [13, 54, 47], ⟨245, true, (182421/500000)⟩⟩, ⟨.polynomial 22, [8, 53, 6], ⟨259, true, (515493/1000000)⟩⟩, ⟨.polynomial 23, [49, 48, 14], ⟨145, true, (6217/20000)⟩⟩, ⟨.polynomial 24, [0], ⟨134, false, (13783/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [45, 52, 25, 20, 7, 53], ⟨156, true, (216883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [45, 0, 26, 64, 65, 9], ⟨36, true, (217021/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (217021/1000000)⟩, ⟨156, true, (216883/1000000)⟩, ⟨134, false, (13783/20000)⟩, ⟨145, true, (6217/20000)⟩, ⟨259, true, (515493/1000000)⟩, ⟨245, true, (182421/500000)⟩, ⟨239, true, (511587/1000000)⟩, ⟨123, true, (430213/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 14, 58, 16, 69, 10, 64], ⟨16, true, (138749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [42, 54, 61, 20, 62, 4], ⟨157, true, (24987/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [41, 0, 54, 55, 7, 64], ⟨247, true, (179123/1000000)⟩⟩, ⟨.polynomial 0, [3, 2, 57], ⟨13, true, (44877/100000)⟩⟩, ⟨.polynomial 1, [69, 3, 5], ⟨15, true, (56079/125000)⟩⟩, ⟨.polynomial 25, [2, 65, 58], ⟨245, true, (365123/1000000)⟩⟩, ⟨.polynomial 26, [59, 58, 4], ⟨145, true, (62187/200000)⟩⟩, ⟨.polynomial 27, [73, 6, 3, 72, 53], ⟨36, true, (54727/250000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (54727/250000)⟩, ⟨145, true, (62187/200000)⟩, ⟨245, true, (365123/1000000)⟩, ⟨15, true, (56079/125000)⟩, ⟨13, true, (44877/100000)⟩, ⟨247, true, (179123/1000000)⟩, ⟨157, true, (24987/200000)⟩, ⟨16, true, (138749/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 28, [15, 28, 71, 63, 52], ⟨138, true, (82819/500000)⟩⟩, ⟨.polynomial 29, [66, 0, 65, 64, 11], ⟨358, true, (65189/500000)⟩⟩, ⟨.polynomial 6, [4, 62, 72, 63, 49], ⟨247, true, (44793/250000)⟩⟩, ⟨.polynomial 7, [72, 64, 71, 4, 52], ⟨157, true, (31237/250000)⟩⟩, ⟨.polynomial 30, [7, 66, 11, 67, 59], ⟨156, true, (218887/1000000)⟩⟩, ⟨.polynomial 10, [27, 83, 71, 79, 19, 78, 58], ⟨236, true, (238349/1000000)⟩⟩, ⟨.polynomial 11, [62, 84, 72, 9, 73, 79, 59], ⟨126, true, (112609/1000000)⟩⟩, ⟨.polynomial 12, [69, 23, 63, 81, 50, 80, 61], ⟨369, true, (38907/200000)⟩⟩]
def state8 : List Endpoint := [⟨369, true, (38907/200000)⟩, ⟨126, true, (112609/1000000)⟩, ⟨236, true, (238349/1000000)⟩, ⟨156, true, (218887/1000000)⟩, ⟨157, true, (31237/250000)⟩, ⟨247, true, (44793/250000)⟩, ⟨358, true, (65189/500000)⟩, ⟨138, true, (82819/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨369, true, (38907/200000)⟩, ⟨126, true, (112609/1000000)⟩, ⟨236, true, (238349/1000000)⟩, ⟨156, true, (218887/1000000)⟩, ⟨157, true, (31237/250000)⟩, ⟨247, true, (44793/250000)⟩, ⟨358, true, (65189/500000)⟩, ⟨36, true, (54727/250000)⟩, ⟨13, true, (44877/100000)⟩, ⟨16, true, (138749/1000000)⟩, ⟨259, true, (515493/1000000)⟩, ⟨123, true, (430213/1000000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨149, false, (3563839481/10000000000)⟩, ⟨145, false, (5237880801/10000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (54424515659/100000000000)⟩, ⟨124, true, (3220010753/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 12, 15, 20, 23, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [46, 30, 41, 11, 44, 31, 23], ⟨256, true, (48833/250000)⟩⟩, ⟨.polynomial 15, [45, 13, 35, 9, 44, 31, 20], ⟨69, true, (5569/50000)⟩⟩, ⟨.polynomial 17, [1, 14, 36, 33, 12, 32, 21], ⟨569, true, (59431/250000)⟩⟩, ⟨.polynomial 31, [10, 12, 33], ⟨13, true, (450657/1000000)⟩⟩, ⟨.polynomial 32, [45, 13, 7], ⟨15, true, (112659/250000)⟩⟩, ⟨.polynomial 18, [46, 3, 2], ⟨59, true, (55263/125000)⟩⟩, ⟨.polynomial 19, [8, 7, 36], ⟨123, true, (221979/500000)⟩⟩, ⟨.polynomial 20, [9, 41, 7], ⟨239, true, (131471/250000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (131471/250000)⟩, ⟨123, true, (221979/500000)⟩, ⟨59, true, (55263/125000)⟩, ⟨15, true, (112659/250000)⟩, ⟨13, true, (450657/1000000)⟩, ⟨569, true, (59431/250000)⟩, ⟨69, true, (5569/50000)⟩, ⟨256, true, (48833/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [13, 44, 37], ⟨245, true, (91293/250000)⟩⟩, ⟨.polynomial 22, [8, 43, 6], ⟨259, true, (65757/125000)⟩⟩, ⟨.polynomial 23, [39, 38, 14], ⟨145, true, (77737/250000)⟩⟩, ⟨.polynomial 33, [0, 25], ⟨459, true, (105503/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (172263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [36, 43, 22, 20, 8, 44], ⟨156, true, (109593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [36, 0, 23, 55, 56, 10], ⟨36, true, (219189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [33, 15, 49, 17, 60, 11, 55], ⟨16, true, (2178/15625)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (2178/15625)⟩, ⟨36, true, (219189/1000000)⟩, ⟨156, true, (109593/500000)⟩, ⟨134, false, (172263/250000)⟩, ⟨459, true, (105503/1000000)⟩, ⟨145, true, (77737/250000)⟩, ⟨259, true, (65757/125000)⟩, ⟨245, true, (91293/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [33, 45, 52, 21, 53, 5], ⟨157, true, (124949/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [32, 0, 45, 46, 8, 55], ⟨247, true, (179181/1000000)⟩⟩, ⟨.polynomial 0, [3, 2, 48], ⟨13, true, (451581/1000000)⟩⟩, ⟨.polynomial 1, [60, 3, 5], ⟨15, true, (225789/500000)⟩⟩, ⟨.polynomial 25, [2, 56, 49], ⟨245, true, (365181/1000000)⟩⟩, ⟨.polynomial 26, [50, 49, 4], ⟨145, true, (310949/1000000)⟩⟩, ⟨.polynomial 27, [64, 6, 3, 63, 44], ⟨36, true, (220031/1000000)⟩⟩, ⟨.polynomial 28, [16, 29, 62, 54, 43], ⟨138, true, (8481/50000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (8481/50000)⟩, ⟨36, true, (220031/1000000)⟩, ⟨145, true, (310949/1000000)⟩, ⟨245, true, (365181/1000000)⟩, ⟨15, true, (225789/500000)⟩, ⟨13, true, (451581/1000000)⟩, ⟨247, true, (179181/1000000)⟩, ⟨157, true, (124949/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [57, 0, 56, 55, 11], ⟨358, true, (32827/250000)⟩⟩, ⟨.polynomial 6, [4, 53, 63, 54, 40], ⟨247, true, (179183/1000000)⟩⟩, ⟨.polynomial 7, [63, 55, 62, 4, 43], ⟨157, true, (2499/20000)⟩⟩, ⟨.polynomial 30, [7, 57, 11, 58, 50], ⟨156, true, (220031/1000000)⟩⟩, ⟨.polynomial 10, [28, 74, 62, 70, 20, 69, 49], ⟨236, true, (241637/1000000)⟩⟩, ⟨.polynomial 11, [53, 75, 63, 9, 64, 70, 50], ⟨126, true, (113047/1000000)⟩⟩, ⟨.polynomial 12, [60, 24, 54, 72, 42, 71, 52], ⟨369, true, (12231/62500)⟩⟩, ⟨.polynomial 14, [77, 61, 72, 24, 75, 62, 54], ⟨256, true, (197377/1000000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (197377/1000000)⟩, ⟨369, true, (12231/62500)⟩, ⟨126, true, (113047/1000000)⟩, ⟨236, true, (241637/1000000)⟩, ⟨156, true, (220031/1000000)⟩, ⟨157, true, (2499/20000)⟩, ⟨247, true, (179183/1000000)⟩, ⟨358, true, (32827/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨256, true, (197377/1000000)⟩, ⟨369, true, (12231/62500)⟩, ⟨126, true, (113047/1000000)⟩, ⟨236, true, (241637/1000000)⟩, ⟨156, true, (220031/1000000)⟩, ⟨157, true, (2499/20000)⟩, ⟨247, true, (179183/1000000)⟩, ⟨358, true, (32827/250000)⟩, ⟨36, true, (220031/1000000)⟩, ⟨13, true, (451581/1000000)⟩, ⟨16, true, (2178/15625)⟩, ⟨459, true, (105503/1000000)⟩, ⟨259, true, (65757/125000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 16, 20, 22, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 15, [41, 13, 33, 9, 40, 29, 18], ⟨69, true, (111799/1000000)⟩⟩, ⟨.polynomial 17, [1, 14, 34, 31, 13, 30, 19], ⟨569, true, (239913/1000000)⟩⟩, ⟨.polynomial 31, [10, 12, 31], ⟨13, true, (452423/1000000)⟩⟩, ⟨.polynomial 32, [41, 13, 7], ⟨15, true, (452423/1000000)⟩⟩, ⟨.polynomial 18, [42, 3, 2], ⟨59, true, (55589/125000)⟩⟩, ⟨.polynomial 19, [8, 7, 34], ⟨123, true, (111921/250000)⟩⟩, ⟨.polynomial 20, [9, 39, 7], ⟨239, true, (530333/1000000)⟩⟩, ⟨.polynomial 22, [7, 40, 5], ⟨259, true, (53029/100000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (53029/100000)⟩, ⟨239, true, (530333/1000000)⟩, ⟨123, true, (111921/250000)⟩, ⟨59, true, (55589/125000)⟩, ⟨15, true, (452423/1000000)⟩, ⟨13, true, (452423/1000000)⟩, ⟨569, true, (239913/1000000)⟩, ⟨69, true, (111799/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [36, 35, 13], ⟨145, true, (6219/20000)⟩⟩, ⟨.polynomial 24, [0], ⟨134, false, (13781/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [32, 39, 20, 18, 6, 40], ⟨156, true, (220157/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [32, 0, 21, 49, 50, 8], ⟨36, true, (220157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 13, 45, 15, 54, 9, 49], ⟨16, true, (139621/1000000)⟩⟩, ⟨.polynomial 0, [1, 0, 42], ⟨13, true, (226389/500000)⟩⟩, ⟨.polynomial 1, [52, 1, 3], ⟨15, true, (226389/500000)⟩⟩, ⟨.polynomial 27, [54, 2, 1, 53, 36], ⟨36, true, (11023/50000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (11023/50000)⟩, ⟨15, true, (226389/500000)⟩, ⟨13, true, (226389/500000)⟩, ⟨16, true, (139621/1000000)⟩, ⟨36, true, (220157/1000000)⟩, ⟨156, true, (220157/1000000)⟩, ⟨134, false, (13781/20000)⟩, ⟨145, true, (6219/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [10, 23, 52, 46, 35], ⟨138, true, (85439/500000)⟩⟩, ⟨.polynomial 29, [49, 0, 48, 47, 7], ⟨358, true, (131597/1000000)⟩⟩, ⟨.polynomial 30, [3, 47, 5, 48, 40], ⟨156, true, (11023/50000)⟩⟩, ⟨.polynomial 10, [20, 62, 52, 58, 12, 57, 39], ⟨236, true, (48533/200000)⟩⟩, ⟨.polynomial 11, [43, 63, 53, 5, 54, 58, 40], ⟨126, true, (56613/500000)⟩⟩, ⟨.polynomial 12, [50, 16, 44, 60, 34, 59, 42], ⟨369, true, (49021/250000)⟩⟩, ⟨.polynomial 14, [65, 51, 60, 16, 63, 52, 44], ⟨256, true, (49483/250000)⟩⟩, ⟨.polynomial 15, [64, 36, 56, 9, 63, 52, 41], ⟨69, true, (55989/500000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (55989/500000)⟩, ⟨256, true, (49483/250000)⟩, ⟨369, true, (49021/250000)⟩, ⟨126, true, (56613/500000)⟩, ⟨236, true, (48533/200000)⟩, ⟨156, true, (11023/50000)⟩, ⟨358, true, (131597/1000000)⟩, ⟨138, true, (85439/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [1, 37, 57, 54, 16, 53, 42], ⟨569, true, (240711/1000000)⟩⟩, ⟨.polynomial 31, [9, 12, 54], ⟨13, true, (453081/1000000)⟩⟩, ⟨.polynomial 32, [64, 13, 7], ⟨15, true, (453081/1000000)⟩⟩, ⟨.polynomial 18, [65, 3, 2], ⟨59, true, (445689/1000000)⟩⟩, ⟨.polynomial 19, [8, 7, 57], ⟨123, true, (448891/1000000)⟩⟩, ⟨.polynomial 20, [9, 62, 7], ⟨239, true, (531749/1000000)⟩⟩, ⟨.polynomial 22, [7, 63, 5], ⟨259, true, (531643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [53, 60, 18, 15, 4, 61], ⟨156, true, (110253/500000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (110253/500000)⟩, ⟨259, true, (531643/1000000)⟩, ⟨239, true, (531749/1000000)⟩, ⟨123, true, (448891/1000000)⟩, ⟨59, true, (445689/1000000)⟩, ⟨15, true, (453081/1000000)⟩, ⟨13, true, (453081/1000000)⟩, ⟨569, true, (240711/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [53, 0, 19, 70, 71, 6], ⟨36, true, (110253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 11, 66, 13, 75, 7, 70], ⟨16, true, (69853/500000)⟩⟩, ⟨.polynomial 0, [1, 0, 63], ⟨13, true, (113303/250000)⟩⟩, ⟨.polynomial 1, [73, 1, 3], ⟨15, true, (113303/250000)⟩⟩, ⟨.polynomial 27, [75, 2, 1, 74, 57], ⟨36, true, (110309/500000)⟩⟩, ⟨.polynomial 28, [8, 19, 73, 67, 56], ⟨138, true, (2141/12500)⟩⟩, ⟨.polynomial 29, [70, 0, 69, 68, 28], ⟨358, true, (131689/1000000)⟩⟩, ⟨.polynomial 30, [3, 68, 5, 69, 61], ⟨156, true, (110309/500000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (110309/500000)⟩, ⟨358, true, (131689/1000000)⟩, ⟨138, true, (2141/12500)⟩, ⟨36, true, (110309/500000)⟩, ⟨15, true, (113303/250000)⟩, ⟨13, true, (113303/250000)⟩, ⟨16, true, (69853/500000)⟩, ⟨36, true, (110253/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (110309/500000)⟩, ⟨358, true, (131689/1000000)⟩, ⟨36, true, (110309/500000)⟩, ⟨15, true, (113303/250000)⟩, ⟨13, true, (113303/250000)⟩, ⟨16, true, (69853/500000)⟩, ⟨259, true, (531643/1000000)⟩, ⟨239, true, (531749/1000000)⟩, ⟨123, true, (448891/1000000)⟩, ⟨59, true, (445689/1000000)⟩, ⟨369, true, (49021/250000)⟩, ⟨134, false, (13781/20000)⟩, ⟨157, true, (2499/20000)⟩, ⟨247, true, (179183/1000000)⟩, ⟨459, true, (105503/1000000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 18, 30, 45, 46, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [10, 45, 35, 41, 7, 40, 22], ⟨236, true, (121499/500000)⟩⟩, ⟨.polynomial 11, [26, 46, 36, 4, 37, 41, 23], ⟨126, true, (11329/100000)⟩⟩, ⟨.polynomial 12, [33, 11, 27, 43, 17, 42, 25], ⟨369, true, (19623/100000)⟩⟩, ⟨.polynomial 14, [48, 34, 43, 11, 46, 35, 27], ⟨256, true, (198111/1000000)⟩⟩, ⟨.polynomial 15, [47, 19, 39, 8, 46, 35, 24], ⟨69, true, (56021/500000)⟩⟩, ⟨.polynomial 17, [1, 20, 40, 37, 11, 36, 25], ⟨569, true, (240967/1000000)⟩⟩, ⟨.polynomial 31, [8, 11, 37], ⟨13, true, (113331/250000)⟩⟩, ⟨.polynomial 32, [47, 12, 7], ⟨15, true, (113331/250000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (113331/250000)⟩, ⟨13, true, (113331/250000)⟩, ⟨569, true, (240967/1000000)⟩, ⟨69, true, (56021/500000)⟩, ⟨256, true, (198111/1000000)⟩, ⟨369, true, (19623/100000)⟩, ⟨126, true, (11329/100000)⟩, ⟨236, true, (121499/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [48, 3, 2], ⟨59, true, (446009/1000000)⟩⟩, ⟨.polynomial 19, [8, 7, 40], ⟨123, true, (56161/125000)⟩⟩, ⟨.polynomial 20, [9, 45, 7], ⟨239, true, (133057/250000)⟩⟩, ⟨.polynomial 22, [7, 46, 5], ⟨259, true, (266039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [36, 43, 17, 14, 4, 44], ⟨156, true, (44127/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [36, 0, 18, 53, 54, 6], ⟨36, true, (44127/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [33, 11, 49, 13, 58, 7, 53], ⟨16, true, (69869/500000)⟩⟩, ⟨.polynomial 0, [1, 0, 46], ⟨13, true, (453373/1000000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (453373/1000000)⟩, ⟨16, true, (69869/500000)⟩, ⟨36, true, (44127/200000)⟩, ⟨156, true, (44127/200000)⟩, ⟨259, true, (266039/500000)⟩, ⟨239, true, (133057/250000)⟩, ⟨123, true, (56161/125000)⟩, ⟨59, true, (446009/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [56, 1, 3], ⟨15, true, (453373/1000000)⟩⟩, ⟨.polynomial 27, [58, 2, 1, 57, 40], ⟨36, true, (220677/1000000)⟩⟩, ⟨.polynomial 28, [8, 19, 56, 50, 39], ⟨138, true, (171411/1000000)⟩⟩, ⟨.polynomial 29, [53, 0, 52, 51, 30], ⟨358, true, (131719/1000000)⟩⟩, ⟨.polynomial 30, [3, 51, 5, 52, 44], ⟨156, true, (220677/1000000)⟩⟩, ⟨.polynomial 10, [18, 66, 56, 62, 10, 61, 43], ⟨236, true, (60779/250000)⟩⟩, ⟨.polynomial 11, [47, 67, 57, 5, 58, 62, 44], ⟨126, true, (56657/500000)⟩⟩, ⟨.polynomial 12, [54, 14, 48, 64, 38, 63, 46], ⟨369, true, (196277/1000000)⟩⟩]
def state20 : List Endpoint := [⟨369, true, (196277/1000000)⟩, ⟨126, true, (56657/500000)⟩, ⟨236, true, (60779/250000)⟩, ⟨156, true, (220677/1000000)⟩, ⟨358, true, (131719/1000000)⟩, ⟨138, true, (171411/1000000)⟩, ⟨36, true, (220677/1000000)⟩, ⟨15, true, (453373/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [69, 55, 64, 14, 67, 56, 48], ⟨256, true, (198171/1000000)⟩⟩, ⟨.polynomial 15, [68, 40, 60, 9, 67, 56, 45], ⟨69, true, (56033/500000)⟩⟩, ⟨.polynomial 17, [1, 41, 61, 58, 14, 57, 46], ⟨569, true, (241049/1000000)⟩⟩, ⟨.polynomial 31, [9, 12, 58], ⟨13, true, (90683/200000)⟩⟩, ⟨.polynomial 32, [68, 13, 7], ⟨15, true, (90683/200000)⟩⟩, ⟨.polynomial 18, [69, 3, 2], ⟨59, true, (89223/200000)⟩⟩, ⟨.polynomial 19, [8, 7, 61], ⟨123, true, (44943/100000)⟩⟩, ⟨.polynomial 20, [9, 66, 7], ⟨239, true, (532393/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (532393/1000000)⟩, ⟨123, true, (44943/100000)⟩, ⟨59, true, (89223/200000)⟩, ⟨15, true, (90683/200000)⟩, ⟨13, true, (90683/200000)⟩, ⟨569, true, (241049/1000000)⟩, ⟨69, true, (56033/500000)⟩, ⟨256, true, (198171/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [7, 67, 5], ⟨259, true, (26611/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [57, 64, 18, 15, 4, 65], ⟨156, true, (55171/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [57, 0, 19, 74, 75, 6], ⟨36, true, (55171/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 11, 70, 13, 79, 7, 74], ⟨16, true, (559/4000)⟩⟩, ⟨.polynomial 0, [1, 0, 67], ⟨13, true, (226717/500000)⟩⟩, ⟨.polynomial 1, [77, 1, 3], ⟨15, true, (226717/500000)⟩⟩, ⟨.polynomial 27, [79, 2, 1, 78, 61], ⟨36, true, (220699/1000000)⟩⟩, ⟨.polynomial 28, [8, 19, 77, 71, 60], ⟨138, true, (2679/15625)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (2679/15625)⟩, ⟨36, true, (220699/1000000)⟩, ⟨15, true, (226717/500000)⟩, ⟨13, true, (226717/500000)⟩, ⟨16, true, (559/4000)⟩, ⟨36, true, (55171/250000)⟩, ⟨156, true, (55171/250000)⟩, ⟨259, true, (26611/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨138, true, (2679/15625)⟩, ⟨36, true, (220699/1000000)⟩, ⟨15, true, (226717/500000)⟩, ⟨13, true, (226717/500000)⟩, ⟨16, true, (559/4000)⟩, ⟨259, true, (26611/50000)⟩, ⟨239, true, (532393/1000000)⟩, ⟨123, true, (44943/100000)⟩, ⟨59, true, (89223/200000)⟩, ⟨369, true, (196277/1000000)⟩, ⟨134, false, (13781/20000)⟩, ⟨157, true, (2499/20000)⟩, ⟨247, true, (179183/1000000)⟩, ⟨459, true, (105503/1000000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (11083649787/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨29, true, (11083649787/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 7, 8, 9, 10, 16, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [33, 0, 32, 31, 10], ⟨358, true, (131729/1000000)⟩⟩, ⟨.polynomial 30, [3, 31, 5, 32, 24], ⟨156, true, (220699/1000000)⟩⟩, ⟨.polynomial 10, [11, 46, 36, 42, 8, 41, 23], ⟨236, true, (48631/200000)⟩⟩, ⟨.polynomial 11, [27, 47, 37, 5, 38, 42, 24], ⟨126, true, (113323/1000000)⟩⟩, ⟨.polynomial 12, [34, 12, 28, 44, 18, 43, 26], ⟨369, true, (196293/1000000)⟩⟩, ⟨.polynomial 14, [49, 35, 44, 12, 47, 36, 28], ⟨256, true, (12387/62500)⟩⟩, ⟨.polynomial 15, [48, 20, 40, 9, 47, 36, 25], ⟨69, true, (4483/40000)⟩⟩, ⟨.polynomial 17, [1, 21, 41, 38, 12, 37, 26], ⟨569, true, (241077/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (241077/1000000)⟩, ⟨69, true, (4483/40000)⟩, ⟨256, true, (12387/62500)⟩, ⟨369, true, (196293/1000000)⟩, ⟨126, true, (113323/1000000)⟩, ⟨236, true, (48631/200000)⟩, ⟨156, true, (220699/1000000)⟩, ⟨358, true, (131729/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [9, 12, 38], ⟨13, true, (453449/1000000)⟩⟩, ⟨.polynomial 32, [48, 13, 7], ⟨15, true, (453449/1000000)⟩⟩, ⟨.polynomial 18, [49, 3, 2], ⟨59, true, (55769/125000)⟩⟩, ⟨.polynomial 19, [8, 7, 41], ⟨123, true, (224739/500000)⟩⟩, ⟨.polynomial 20, [9, 46, 7], ⟨239, true, (16639/31250)⟩⟩, ⟨.polynomial 22, [7, 47, 5], ⟨259, true, (532269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [37, 44, 18, 15, 4, 45], ⟨156, true, (110351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [37, 0, 19, 54, 55, 6], ⟨36, true, (110351/500000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (110351/500000)⟩, ⟨156, true, (110351/500000)⟩, ⟨259, true, (532269/1000000)⟩, ⟨239, true, (16639/31250)⟩, ⟨123, true, (224739/500000)⟩, ⟨59, true, (55769/125000)⟩, ⟨15, true, (453449/1000000)⟩, ⟨13, true, (453449/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [34, 11, 50, 13, 59, 7, 54], ⟨16, true, (69877/500000)⟩⟩, ⟨.polynomial 0, [1, 0, 47], ⟨13, true, (28341/62500)⟩⟩, ⟨.polynomial 1, [57, 1, 3], ⟨15, true, (28341/62500)⟩⟩, ⟨.polynomial 27, [59, 2, 1, 58, 41], ⟨36, true, (220707/1000000)⟩⟩, ⟨.polynomial 28, [8, 19, 57, 51, 40], ⟨138, true, (171471/1000000)⟩⟩, ⟨.polynomial 29, [54, 0, 53, 52, 31], ⟨358, true, (32933/250000)⟩⟩, ⟨.polynomial 30, [3, 52, 5, 53, 45], ⟨156, true, (220707/1000000)⟩⟩, ⟨.polynomial 10, [18, 67, 57, 63, 10, 62, 44], ⟨236, true, (7599/31250)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (7599/31250)⟩, ⟨156, true, (220707/1000000)⟩, ⟨358, true, (32933/250000)⟩, ⟨138, true, (171471/1000000)⟩, ⟨36, true, (220707/1000000)⟩, ⟨15, true, (28341/62500)⟩, ⟨13, true, (28341/62500)⟩, ⟨16, true, (69877/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [48, 68, 58, 5, 59, 63, 45], ⟨126, true, (113327/1000000)⟩⟩, ⟨.polynomial 12, [55, 14, 49, 65, 39, 64, 47], ⟨369, true, (196299/1000000)⟩⟩, ⟨.polynomial 14, [70, 56, 65, 14, 68, 57, 49], ⟨256, true, (198199/1000000)⟩⟩, ⟨.polynomial 15, [69, 41, 61, 9, 68, 57, 46], ⟨69, true, (112079/1000000)⟩⟩, ⟨.polynomial 17, [1, 42, 62, 59, 14, 58, 47], ⟨569, true, (120543/500000)⟩⟩, ⟨.polynomial 34, [60, 56, 8, 58, 7, 57, 44], ⟨347, true, (29697/250000)⟩⟩, ⟨.polynomial 31, [10, 13, 60], ⟨13, true, (453461/1000000)⟩⟩, ⟨.polynomial 32, [70, 14, 8], ⟨15, true, (453461/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (453461/1000000)⟩, ⟨13, true, (453461/1000000)⟩, ⟨347, true, (29697/250000)⟩, ⟨569, true, (120543/500000)⟩, ⟨69, true, (112079/1000000)⟩, ⟨256, true, (198199/1000000)⟩, ⟨369, true, (196299/1000000)⟩, ⟨126, true, (113327/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨15, true, (453461/1000000)⟩, ⟨13, true, (453461/1000000)⟩, ⟨347, true, (29697/250000)⟩, ⟨569, true, (120543/500000)⟩, ⟨69, true, (112079/1000000)⟩, ⟨256, true, (198199/1000000)⟩, ⟨369, true, (196299/1000000)⟩, ⟨126, true, (113327/1000000)⟩, ⟨236, true, (7599/31250)⟩, ⟨358, true, (32933/250000)⟩, ⟨36, true, (220707/1000000)⟩, ⟨16, true, (69877/500000)⟩, ⟨134, false, (13781/20000)⟩, ⟨157, true, (2499/20000)⟩, ⟨247, true, (179183/1000000)⟩, ⟨459, true, (105503/1000000)⟩, ⟨139, true, (187779/1000000)⟩, ⟨158, false, (38694308573/50000000000)⟩, ⟨135, false, (210577/250000)⟩, ⟨245, false, (127303688477/200000000000)⟩, ⟨239, false, (716973/1000000)⟩, ⟨123, false, (624046846443/1000000000000)⟩, ⟨235, false, (716973/1000000)⟩, ⟨59, false, (124984884279/200000000000)⟩, ⟨15, false, (78124698731/125000000000)⟩, ⟨13, false, (78124698731/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (342639/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (39423/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (342639/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39444656411/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 18, [40, 4, 3], ⟨59, true, (89233/200000)⟩⟩, ⟨.polynomial 19, [9, 8, 33], ⟨123, true, (89899/200000)⟩⟩, ⟨.polynomial 20, [10, 38, 8], ⟨239, true, (532467/1000000)⟩⟩, ⟨.polynomial 22, [8, 39, 6], ⟨259, true, (106457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [29, 36, 15, 14, 4, 37], ⟨156, true, (55177/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [29, 0, 16, 45, 46, 6], ⟨36, true, (55177/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 12, 42, 14, 49, 7, 45], ⟨16, true, (34939/250000)⟩⟩, ⟨.polynomial 0, [1, 0, 39], ⟨13, true, (56683/125000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (56683/125000)⟩, ⟨16, true, (34939/250000)⟩, ⟨36, true, (55177/250000)⟩, ⟨156, true, (55177/250000)⟩, ⟨259, true, (106457/200000)⟩, ⟨239, true, (532467/1000000)⟩, ⟨123, true, (89899/200000)⟩, ⟨59, true, (89233/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 1, [48, 1, 3], ⟨15, true, (56683/125000)⟩⟩, ⟨.polynomial 27, [50, 2, 1, 49, 33], ⟨36, true, (220711/1000000)⟩⟩, ⟨.polynomial 28, [8, 19, 48, 43, 32], ⟨138, true, (42869/250000)⟩⟩, ⟨.polynomial 29, [46, 0, 45, 44, 23], ⟨358, true, (131733/1000000)⟩⟩, ⟨.polynomial 10, [18, 56, 48, 53, 9, 52, 35], ⟨236, true, (243173/1000000)⟩⟩, ⟨.polynomial 12, [45, 12, 39, 54, 29, 53, 37], ⟨369, true, (1963/10000)⟩⟩, ⟨.polynomial 14, [58, 46, 54, 12, 56, 47, 39], ⟨256, true, (198201/1000000)⟩⟩, ⟨.polynomial 17, [0, 31, 51, 48, 11, 47, 36], ⟨569, true, (241089/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (241089/1000000)⟩, ⟨256, true, (198201/1000000)⟩, ⟨369, true, (1963/10000)⟩, ⟨236, true, (243173/1000000)⟩, ⟨358, true, (131733/1000000)⟩, ⟨138, true, (42869/250000)⟩, ⟨36, true, (220711/1000000)⟩, ⟨15, true, (56683/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [57, 46, 7, 18, 8, 47, 34], ⟨47, true, (2371/12500)⟩⟩, ⟨.polynomial 34, [50, 46, 6, 48, 5, 47, 34], ⟨347, true, (118789/1000000)⟩⟩, ⟨.polynomial 20, [5, 54, 4], ⟨239, true, (532473/1000000)⟩⟩, ⟨.polynomial 22, [4, 55, 3], ⟨259, true, (53229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [45, 52, 13, 10, 3, 2, 50], ⟨467, true, (1768/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [40, 52, 58, 35, 1, 36], ⟨579, true, (46593/500000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (46593/500000)⟩, ⟨467, true, (1768/15625)⟩, ⟨259, true, (53229/100000)⟩, ⟨239, true, (532473/1000000)⟩, ⟨347, true, (118789/1000000)⟩, ⟨47, true, (2371/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-532473/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-53229/100000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((13781/20000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-46593/500000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-2499/20000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-1768/15625),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨239, true, (532473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((532473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (53229/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((53229/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (13781/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((13781/20000):ℚ):ℝ) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (46593/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((46593/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (2499/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((2499/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (1768/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((1768/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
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
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((33151/250000),(25137/125000)), ((63303/500000),(230519/1000000)), ((360909/500000),(206667/250000)), ((466917/1000000),(334573/500000)), ((360909/500000),(206667/250000)), ((796783/1000000),(433583/500000)), ((4391/20000),(53523/200000)), ((474897/1000000),(131313/250000)), ((295087/500000),(24449/31250)), ((627449/1000000),(211061/250000)), ((911151/1000000),1), ((33151/250000),(334833/1000000)), ((63303/500000),(23083/100000)), ((930001/1000000),1)]

def box0 : Box := [((129711/1000000),(59283/250000)), ((3139/25000),(61967/200000)), ((342639/500000),(420971/500000)), ((85061/200000),(718141/1000000)), ((342639/500000),(210577/250000)), ((74813/100000),(870391/1000000)), ((21777/100000),(297853/1000000)), ((45861/100000),(540393/1000000)), ((13009/25000),(863669/1000000)), ((140477/250000),(874009/1000000)), ((435821/500000),1), ((16219/125000),(422643/1000000)), ((3139/25000),(155009/500000)), ((442161/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129711/1000000)⟩, ⟨1,1,true,(3139/25000)⟩, ⟨2,12,true,(3139/25000)⟩, ⟨3,11,true,(16219/125000)⟩, ⟨4,1,false,(61967/200000)⟩, ⟨5,12,false,(155009/500000)⟩, ⟨6,2,false,(420971/500000)⟩, ⟨6,10,true,(435821/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129711/1000000),(59283/250000)), ((3139/25000),(61967/200000)), ((171579/250000),(420971/500000)), ((85061/200000),(677959/1000000)), ((342639/500000),(210577/250000)), ((767613/1000000),(108781/125000)), ((21777/100000),(291383/1000000)), ((45861/100000),(267349/500000)), ((13009/25000),(824631/1000000)), ((140477/250000),(874009/1000000)), ((435821/500000),1), ((16219/125000),(422643/1000000)), ((3139/25000),(155009/500000)), ((448043/500000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(677959/1000000)⟩, ⟨8,5,false,(108781/125000)⟩, ⟨8,13,true,(448043/500000)⟩, ⟨9,2,true,(171579/250000)⟩, ⟨9,5,true,(767613/1000000)⟩, ⟨9,6,false,(291383/1000000)⟩, ⟨9,7,false,(267349/500000)⟩, ⟨10,8,false,(824631/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129711/1000000),(59283/250000)), ((3139/25000),(282067/1000000)), ((171579/250000),(420971/500000)), ((85061/200000),(677959/1000000)), ((342639/500000),(210577/250000)), ((767613/1000000),(108781/125000)), ((683/3125),(291383/1000000)), ((45861/100000),(267349/500000)), ((67783/125000),(824631/1000000)), ((115667/200000),(432461/500000)), ((435821/500000),1), ((16219/125000),(422643/1000000)), ((3139/25000),(284351/1000000)), ((448043/500000),1)]
def cutGroup2 : List Cut := [⟨11,9,false,(217497/250000)⟩, ⟨12,9,false,(432461/500000)⟩, ⟨13,9,true,(36089/62500)⟩, ⟨14,9,true,(115667/200000)⟩, ⟨15,8,true,(67783/125000)⟩, ⟨16,1,false,(282067/1000000)⟩, ⟨16,6,true,(683/3125)⟩, ⟨16,12,false,(284351/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((129711/1000000),(222559/1000000)), ((3139/25000),(282067/1000000)), ((699307/1000000),(420971/500000)), ((85083/200000),(677959/1000000)), ((699307/1000000),(420971/500000)), ((767613/1000000),(108781/125000)), ((683/3125),(142553/500000)), ((232971/500000),(267349/500000)), ((67783/125000),(16237/20000)), ((115667/200000),(432461/500000)), ((435821/500000),1), ((16219/125000),(422643/1000000)), ((3139/25000),(284351/1000000)), ((448043/500000),1)]
def cutGroup3 : List Cut := [⟨17,0,false,(222559/1000000)⟩, ⟨17,4,true,(699307/1000000)⟩, ⟨17,6,false,(142553/500000)⟩, ⟨17,7,true,(232971/500000)⟩, ⟨18,8,false,(16237/20000)⟩, ⟨19,2,true,(699307/1000000)⟩, ⟨19,4,false,(420971/500000)⟩, ⟨20,3,true,(85083/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129819/1000000),(222559/1000000)), ((3139/25000),(282067/1000000)), ((699307/1000000),(12974/15625)), ((6861/15625),(677959/1000000)), ((699307/1000000),(12974/15625)), ((767613/1000000),(217011/250000)), ((683/3125),(142553/500000)), ((232971/500000),(267349/500000)), ((67783/125000),(16237/20000)), ((115667/200000),(432461/500000)), ((435821/500000),1), ((129819/1000000),(184337/500000)), ((125977/1000000),(284351/1000000)), ((448043/500000),1)]
def cutGroup4 : List Cut := [⟨21,0,true,(129819/1000000)⟩, ⟨22,11,true,(129819/1000000)⟩, ⟨23,2,false,(12974/15625)⟩, ⟨23,3,true,(6861/15625)⟩, ⟨23,11,false,(184337/500000)⟩, ⟨24,4,false,(12974/15625)⟩, ⟨25,5,false,(217011/250000)⟩, ⟨26,12,true,(125977/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66017/500000),(222559/1000000)), ((31589/250000),(282067/1000000)), ((699307/1000000),(6637/8000)), ((441391/1000000),(677959/1000000)), ((699307/1000000),(12974/15625)), ((767613/1000000),(217011/250000)), ((683/3125),(142553/500000)), ((232971/500000),(267349/500000)), ((67783/125000),(16237/20000)), ((115667/200000),(432461/500000)), ((35803/40000),1), ((66053/500000),(184337/500000)), ((31589/250000),(284351/1000000)), ((448043/500000),1)]
def cutGroup5 : List Cut := [⟨27,1,true,(125977/1000000)⟩, ⟨0,0,true,(66017/500000)⟩, ⟨1,1,true,(31589/250000)⟩, ⟨2,12,true,(31589/250000)⟩, ⟨3,11,true,(66053/500000)⟩, ⟨6,2,false,(6637/8000)⟩, ⟨6,3,true,(441391/1000000)⟩, ⟨6,10,true,(35803/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66017/500000),(222559/1000000)), ((31589/250000),(282067/1000000)), ((140657/200000),(6637/8000)), ((441391/1000000),(168229/250000)), ((699307/1000000),(12974/15625)), ((784789/1000000),(433947/500000)), ((683/3125),(277073/1000000)), ((232971/500000),(263577/500000)), ((67783/125000),(40131/50000)), ((115667/200000),(432461/500000)), ((35803/40000),1), ((66053/500000),(184337/500000)), ((31589/250000),(284351/1000000)), ((914979/1000000),1)]
def cutGroup6 : List Cut := [⟨7,3,false,(168229/250000)⟩, ⟨8,5,false,(433947/500000)⟩, ⟨8,13,true,(914979/1000000)⟩, ⟨9,2,true,(140657/200000)⟩, ⟨9,5,true,(784789/1000000)⟩, ⟨9,6,false,(277073/1000000)⟩, ⟨9,7,false,(263577/500000)⟩, ⟨10,8,false,(40131/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66017/500000),(205177/1000000)), ((31589/250000),(248419/1000000)), ((140657/200000),(6637/8000)), ((441391/1000000),(168229/250000)), ((699307/1000000),(12974/15625)), ((784789/1000000),(433947/500000)), ((54839/250000),(277073/1000000)), ((232971/500000),(263577/500000)), ((564369/1000000),(40131/50000)), ((60217/100000),(426559/500000)), ((35803/40000),1), ((66053/500000),(184337/500000)), ((31589/250000),(62557/250000)), ((914979/1000000),1)]
def cutGroup7 : List Cut := [⟨12,9,false,(426559/500000)⟩, ⟨13,9,true,(592391/1000000)⟩, ⟨14,9,true,(60217/100000)⟩, ⟨15,8,true,(564369/1000000)⟩, ⟨16,1,false,(248419/1000000)⟩, ⟨16,6,true,(54839/250000)⟩, ⟨16,12,false,(62557/250000)⟩, ⟨17,0,false,(205177/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132239/1000000),(205177/1000000)), ((31589/250000),(248419/1000000)), ((358617/500000),(6637/8000)), ((441391/1000000),(168229/250000)), ((358617/500000),(6637/8000)), ((784789/1000000),(433947/500000)), ((54839/250000),(270843/1000000)), ((473333/1000000),(263577/500000)), ((564369/1000000),(100119/125000)), ((60217/100000),(426559/500000)), ((35803/40000),1), ((132239/1000000),(184337/500000)), ((31589/250000),(62557/250000)), ((914979/1000000),1)]
def cutGroup8 : List Cut := [⟨17,4,true,(358617/500000)⟩, ⟨17,6,false,(270843/1000000)⟩, ⟨17,7,true,(473333/1000000)⟩, ⟨18,8,false,(100119/125000)⟩, ⟨19,2,true,(358617/500000)⟩, ⟨19,4,false,(6637/8000)⟩, ⟨21,0,true,(132239/1000000)⟩, ⟨22,11,true,(132239/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((33143/250000),(205177/1000000)), ((126493/1000000),(248419/1000000)), ((358617/500000),(413997/500000)), ((115283/250000),(168229/250000)), ((358617/500000),(413997/500000)), ((784789/1000000),(433727/500000)), ((54839/250000),(270843/1000000)), ((473333/1000000),(263577/500000)), ((564369/1000000),(100119/125000)), ((60217/100000),(426559/500000)), ((35803/40000),1), ((132239/1000000),(344023/1000000)), ((126493/1000000),(62557/250000)), ((914979/1000000),1)]
def cutGroup9 : List Cut := [⟨23,2,false,(413997/500000)⟩, ⟨23,3,true,(115283/250000)⟩, ⟨23,11,false,(344023/1000000)⟩, ⟨24,4,false,(413997/500000)⟩, ⟨25,5,false,(433727/500000)⟩, ⟨26,12,true,(126493/1000000)⟩, ⟨27,1,true,(126493/1000000)⟩, ⟨0,0,true,(33143/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((33143/250000),(205177/1000000)), ((2531/20000),(248419/1000000)), ((358617/500000),(206971/250000)), ((115369/250000),(334573/500000)), ((358617/500000),(413997/500000)), ((784789/1000000),(867417/1000000)), ((54839/250000),(270843/1000000)), ((473333/1000000),(263577/500000)), ((564369/1000000),(100119/125000)), ((60217/100000),(426559/500000)), ((911151/1000000),1), ((132583/1000000),(344023/1000000)), ((2531/20000),(62557/250000)), ((914979/1000000),1)]
def cutGroup10 : List Cut := [⟨1,1,true,(2531/20000)⟩, ⟨2,12,true,(2531/20000)⟩, ⟨3,11,true,(132583/1000000)⟩, ⟨6,2,false,(206971/250000)⟩, ⟨6,3,true,(115369/250000)⟩, ⟨6,10,true,(911151/1000000)⟩, ⟨7,3,false,(334573/500000)⟩, ⟨8,5,false,(867417/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((33143/250000),(205177/1000000)), ((2531/20000),(248419/1000000)), ((359407/500000),(206971/250000)), ((115369/250000),(334573/500000)), ((358617/500000),(413997/500000)), ((796783/1000000),(867417/1000000)), ((54839/250000),(268909/1000000)), ((473333/1000000),(131313/250000)), ((564369/1000000),(24449/31250)), ((9527/15625),(211061/250000)), ((911151/1000000),1), ((132583/1000000),(344023/1000000)), ((2531/20000),(62557/250000)), ((930001/1000000),1)]
def cutGroup11 : List Cut := [⟨8,13,true,(930001/1000000)⟩, ⟨9,2,true,(359407/500000)⟩, ⟨9,5,true,(796783/1000000)⟩, ⟨9,6,false,(268909/1000000)⟩, ⟨9,7,false,(131313/250000)⟩, ⟨10,8,false,(24449/31250)⟩, ⟨12,9,false,(211061/250000)⟩, ⟨13,9,true,(9527/15625)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((33143/250000),(25137/125000)), ((2531/20000),(230519/1000000)), ((359407/500000),(206971/250000)), ((115369/250000),(334573/500000)), ((360909/500000),(413997/500000)), ((796783/1000000),(867417/1000000)), ((4391/20000),(53523/200000)), ((473333/1000000),(131313/250000)), ((295087/500000),(24449/31250)), ((627449/1000000),(211061/250000)), ((911151/1000000),1), ((132583/1000000),(344023/1000000)), ((2531/20000),(23083/100000)), ((930001/1000000),1)]
def cutGroup12 : List Cut := [⟨14,9,true,(627449/1000000)⟩, ⟨15,8,true,(295087/500000)⟩, ⟨16,1,false,(230519/1000000)⟩, ⟨16,6,true,(4391/20000)⟩, ⟨16,12,false,(23083/100000)⟩, ⟨17,0,false,(25137/125000)⟩, ⟨17,4,true,(360909/500000)⟩, ⟨17,6,false,(53523/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((33151/250000),(25137/125000)), ((2531/20000),(230519/1000000)), ((360909/500000),(206667/250000)), ((466917/1000000),(334573/500000)), ((360909/500000),(206971/250000)), ((796783/1000000),(867417/1000000)), ((4391/20000),(53523/200000)), ((474897/1000000),(131313/250000)), ((295087/500000),(24449/31250)), ((627449/1000000),(211061/250000)), ((911151/1000000),1), ((33151/250000),(334833/1000000)), ((2531/20000),(23083/100000)), ((930001/1000000),1)]
def cutGroup13 : List Cut := [⟨17,7,true,(474897/1000000)⟩, ⟨19,2,true,(360909/500000)⟩, ⟨19,4,false,(206971/250000)⟩, ⟨21,0,true,(33151/250000)⟩, ⟨22,11,true,(33151/250000)⟩, ⟨23,2,false,(206667/250000)⟩, ⟨23,3,true,(466917/1000000)⟩, ⟨23,11,false,(334833/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨24,4,false,(206667/250000)⟩, ⟨25,5,false,(433583/500000)⟩, ⟨26,12,true,(63303/500000)⟩, ⟨27,1,true,(63303/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact coordinate_bounds p hbox hs hstate29


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAPS hBFQ hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.BoundsRmpmmp
