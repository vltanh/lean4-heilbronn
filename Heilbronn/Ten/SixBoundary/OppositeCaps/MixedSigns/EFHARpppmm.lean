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

/-! The scalar contradiction of the HA/EF route Rpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpppmm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (9,2,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,7,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb20 := (Bracket.fact (0,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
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
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,7,9⟩) ht22
      (by decide : Plucker.infer ⟨0,2,5,7,9⟩ tb22 = some (Bracket.fact (0,7,9) true))
  let tb23 := (Bracket.fact (0,7,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨146, false, (32841971/62750000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,6) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((371374867742899/690250000000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(1,[14, 479]), (-1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(1,[46, 167]), (-1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [[(-1,[146, 57]), (1,[167, 45]), (-1,[467, 15]), (-1,[147, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 0 2 5 7
def clause : Clause := [[(-1,[25, 467]), (-1,[257, 46]), (-1,[57, 246]), (1,[27, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 2 5 1 6
def clause : Clause := [[(-1,[125, 467]), (1,[156, 247]), (-1,[126, 457]), (-1,[256, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [[(-1,[124, 567]), (-1,[146, 257]), (-1,[126, 457]), (1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(1,[124, 169]), (-1,[126, 149]), (-1,[129, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,4,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 2 1 0 4 6 7
def clause : Clause := [[(1,[46, 127]), (-1,[467, 12]), (-1,[67, 124]), (-1,[47, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 10], ⟨167, false, (5987/25000)⟩⟩, ⟨.polynomial 1, [6, 39, 16], ⟨47, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [5, 29, 18], ⟨246, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [5, 32, 30], ⟨156, false, (46733/100000)⟩⟩, ⟨.polynomial 4, [56, 47, 52, 51, 11], ⟨24, true, (42733/250000)⟩⟩, ⟨.polynomial 5, [50, 44, 49, 47, 9], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [50, 19, 0, 21, 6], ⟨47, true, (923/6250)⟩⟩, ⟨.polynomial 7, [0, 21, 50, 22, 12], ⟨479, true, (51977/500000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (51977/500000)⟩, ⟨47, true, (923/6250)⟩, ⟨46, true, (68553/500000)⟩, ⟨24, true, (42733/250000)⟩, ⟨156, false, (46733/100000)⟩, ⟨246, false, (100899/200000)⟩, ⟨47, false, (380989/1000000)⟩, ⟨167, false, (5987/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 24, 52, 35, 11], ⟨16, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [43, 20, 35, 32, 11], ⟨139, true, (10349/50000)⟩⟩, ⟨.polynomial 10, [41, 21, 36, 31, 12], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [2, 24, 48, 27, 10], ⟨46, true, (148439/1000000)⟩⟩, ⟨.polynomial 12, [39, 24, 37, 28, 9], ⟨169, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [50, 5, 48, 26, 11], ⟨679, true, (93479/1000000)⟩⟩, ⟨.polynomial 14, [48, 56, 36, 65, 41, 60, 18], ⟨236, true, (30653/200000)⟩⟩, ⟨.polynomial 15, [46, 57, 31, 66, 42, 60, 19], ⟨246, true, (255049/1000000)⟩⟩]
def state1 : List Endpoint := [⟨246, true, (255049/1000000)⟩, ⟨236, true, (30653/200000)⟩, ⟨679, true, (93479/1000000)⟩, ⟨169, true, (102863/1000000)⟩, ⟨46, true, (148439/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨139, true, (10349/50000)⟩, ⟨16, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [47, 58, 32, 67, 43, 61, 13], ⟨15, true, (16683/50000)⟩⟩, ⟨.polynomial 16, [33, 58, 30, 0, 32, 59, 23], ⟨167, true, (9511/100000)⟩⟩, ⟨.polynomial 17, [60, 8, 54, 41, 58, 40, 26], ⟨569, true, (35779/250000)⟩⟩, ⟨.polynomial 18, [70, 32, 47, 7, 60, 3, 20], ⟨27, true, (11797/100000)⟩⟩, ⟨.polynomial 19, [50, 33, 47, 39, 49, 35, 16], ⟨247, true, (212137/1000000)⟩⟩, ⟨.polynomial 20, [52, 31, 37, 49, 48, 40, 18], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [17, 4, 53, 59, 72, 35, 27], ⟨267, true, (118791/1000000)⟩⟩, ⟨.polynomial 22, [3, 64, 51], ⟨25, true, (30397/100000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (30397/100000)⟩, ⟨267, true, (118791/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨247, true, (212137/1000000)⟩, ⟨27, true, (11797/100000)⟩, ⟨569, true, (35779/250000)⟩, ⟨167, true, (9511/100000)⟩, ⟨15, true, (16683/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [29, 12, 15], ⟨146, false, (501311/1000000)⟩⟩, ⟨.polynomial 24, [30, 18, 40], ⟨17, false, (512309/1000000)⟩⟩, ⟨.polynomial 25, [68, 62, 7], ⟨59, true, (82279/250000)⟩⟩, ⟨.polynomial 26, [18, 64, 9], ⟨17, true, (291349/1000000)⟩⟩, ⟨.polynomial 27, [13, 55, 50], ⟨123, true, (67853/200000)⟩⟩, ⟨.polynomial 28, [57, 6, 39], ⟨256, true, (304791/1000000)⟩⟩, ⟨.polynomial 29, [57, 55, 17], ⟨129, true, (288863/1000000)⟩⟩, ⟨.polynomial 30, [46, 44, 13], ⟨146, true, (28111/100000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (28111/100000)⟩, ⟨129, true, (288863/1000000)⟩, ⟨256, true, (304791/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨17, true, (291349/1000000)⟩, ⟨59, true, (82279/250000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨146, false, (501311/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [52, 7], ⟨145, true, (71139/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [38, 1, 24, 21, 6, 50, 44], ⟨569, true, (45287/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [39, 49, 6, 27, 77, 23], ⟨479, true, (108847/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [9, 17, 72, 26, 79, 28], ⟨46, true, (77871/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [10, 18, 73, 27, 31, 67, 15], ⟨246, true, (68547/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [40, 5, 64, 0, 87, 81], ⟨16, true, (103463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [41, 6, 65, 1, 41], ⟨246, false, (100477/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [42, 7, 66, 2, 71, 41], ⟨256, false, (92807/200000)⟩⟩]
def state4 : List Endpoint := [⟨256, false, (92807/200000)⟩, ⟨246, false, (100477/200000)⟩, ⟨16, true, (103463/1000000)⟩, ⟨246, true, (68547/250000)⟩, ⟨46, true, (77871/500000)⟩, ⟨479, true, (108847/1000000)⟩, ⟨569, true, (45287/250000)⟩, ⟨145, true, (71139/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨256, false, (92807/200000)⟩, ⟨246, false, (100477/200000)⟩, ⟨16, true, (103463/1000000)⟩, ⟨246, true, (68547/250000)⟩, ⟨46, true, (77871/500000)⟩, ⟨479, true, (108847/1000000)⟩, ⟨569, true, (45287/250000)⟩, ⟨145, true, (71139/500000)⟩, ⟨146, true, (28111/100000)⟩, ⟨129, true, (288863/1000000)⟩, ⟨256, true, (304791/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨25, true, (30397/100000)⟩, ⟨267, true, (118791/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨167, true, (9511/100000)⟩, ⟨679, true, (93479/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨24, true, (42733/250000)⟩, ⟨167, false, (5987/25000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 22, 26, 29, 35, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 53, 55, 57, 58, 59, 62, 64, 65, 67, 68, 70, 73, 76, 77, 81, 82, 83, 84, 86, 88, 89, 90, 92] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [22, 8, 37, 3, 39, 7], ⟨156, true, (59419/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [23, 9, 38, 4, 10, 18], ⟨169, true, (105159/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [23, 1, 39, 12, 24, 9], ⟨146, false, (17813/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [23, 30, 32, 36, 21, 15, 52], ⟨27, true, (142937/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [1, 19, 33, 34, 50, 8], ⟨47, true, (11091/62500)⟩⟩, ⟨.polynomial 32, [18, 34], ⟨124, true, (718641/1000000)⟩⟩, ⟨.polynomial 0, [33, 21], ⟨125, true, (8687/12500)⟩⟩, ⟨.polynomial 33, [3, 50, 45], ⟨25, true, (328937/1000000)⟩⟩]
def state5 : List Endpoint := [⟨25, true, (328937/1000000)⟩, ⟨125, true, (8687/12500)⟩, ⟨124, true, (718641/1000000)⟩, ⟨47, true, (11091/62500)⟩, ⟨27, true, (142937/1000000)⟩, ⟨146, false, (17813/40000)⟩, ⟨169, true, (105159/1000000)⟩, ⟨156, true, (59419/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [3, 51, 41], ⟨45, true, (5679/15625)⟩⟩, ⟨.polynomial 1, [33, 4, 39], ⟨17, false, (482533/1000000)⟩⟩, ⟨.polynomial 35, [54, 12, 9], ⟨15, true, (434139/1000000)⟩⟩, ⟨.polynomial 36, [55, 52, 17], ⟨59, true, (91787/250000)⟩⟩, ⟨.polynomial 37, [49, 48, 10], ⟨129, true, (291159/1000000)⟩⟩, ⟨.polynomial 38, [42, 18, 29], ⟨469, true, (147663/500000)⟩⟩, ⟨.polynomial 39, [60, 56, 9, 16, 4], ⟨46, true, (85903/500000)⟩⟩, ⟨.polynomial 6, [61, 44, 0, 45, 12], ⟨47, true, (180811/1000000)⟩⟩]
def state6 : List Endpoint := [⟨47, true, (180811/1000000)⟩, ⟨46, true, (85903/500000)⟩, ⟨469, true, (147663/500000)⟩, ⟨129, true, (291159/1000000)⟩, ⟨59, true, (91787/250000)⟩, ⟨15, true, (434139/1000000)⟩, ⟨17, false, (482533/1000000)⟩, ⟨45, true, (5679/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [0, 33, 61, 46, 40], ⟨479, true, (114037/1000000)⟩⟩, ⟨.polynomial 10, [11, 45, 4, 24, 38], ⟨149, true, (64491/500000)⟩⟩, ⟨.polynomial 40, [55, 0, 5, 26, 40], ⟨169, true, (53533/500000)⟩⟩, ⟨.polynomial 41, [49, 46, 48, 33, 38], ⟨457, true, (28107/250000)⟩⟩, ⟨.polynomial 14, [31, 64, 54, 12, 57, 67, 43], ⟨236, true, (168793/1000000)⟩⟩, ⟨.polynomial 15, [15, 65, 29, 13, 58, 12, 44], ⟨246, true, (36573/125000)⟩⟩, ⟨.polynomial 16, [30, 65, 51, 11, 52, 66, 47], ⟨167, true, (108937/1000000)⟩⟩, ⟨.polynomial 42, [52, 11, 6, 67, 9, 66, 48], ⟨679, true, (5233/50000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (5233/50000)⟩, ⟨167, true, (108937/1000000)⟩, ⟨246, true, (36573/125000)⟩, ⟨236, true, (168793/1000000)⟩, ⟨457, true, (28107/250000)⟩, ⟨169, true, (53533/500000)⟩, ⟨149, true, (64491/500000)⟩, ⟨479, true, (114037/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [18, 51, 32, 62, 61, 4, 25], ⟨157, true, (205883/1000000)⟩⟩, ⟨.polynomial 21, [43, 2, 19, 67, 75, 54, 49], ⟨267, true, (124973/1000000)⟩⟩, ⟨.polynomial 24, [50, 10, 56], ⟨17, false, (239589/500000)⟩⟩, ⟨.polynomial 26, [29, 69, 4], ⟨17, true, (1527/5000)⟩⟩, ⟨.polynomial 27, [7, 65, 62], ⟨123, true, (354793/1000000)⟩⟩, ⟨.polynomial 28, [67, 3, 56], ⟨256, true, (310973/1000000)⟩⟩, ⟨.polynomial 29, [67, 66, 11], ⟨129, true, (146533/500000)⟩⟩, ⟨.polynomial 43, [11, 60, 58], ⟨456, true, (74607/250000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (74607/250000)⟩, ⟨129, true, (146533/500000)⟩, ⟨256, true, (310973/1000000)⟩, ⟨123, true, (354793/1000000)⟩, ⟨17, true, (1527/5000)⟩, ⟨17, false, (239589/500000)⟩, ⟨267, true, (124973/1000000)⟩, ⟨157, true, (205883/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (74607/250000)⟩, ⟨129, true, (146533/500000)⟩, ⟨256, true, (310973/1000000)⟩, ⟨123, true, (354793/1000000)⟩, ⟨17, true, (1527/5000)⟩, ⟨17, false, (239589/500000)⟩, ⟨267, true, (124973/1000000)⟩, ⟨157, true, (205883/1000000)⟩, ⟨679, true, (5233/50000)⟩, ⟨167, true, (108937/1000000)⟩, ⟨246, true, (36573/125000)⟩, ⟨457, true, (28107/250000)⟩, ⟨149, true, (64491/500000)⟩, ⟨47, true, (180811/1000000)⟩, ⟨46, true, (85903/500000)⟩, ⟨59, true, (91787/250000)⟩, ⟨25, true, (328937/1000000)⟩, ⟨125, true, (8687/12500)⟩, ⟨146, false, (17813/40000)⟩, ⟨256, false, (92807/200000)⟩, ⟨16, true, (103463/1000000)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 20, 24, 25, 29, 32, 34, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 30, [32, 31, 9], ⟨146, true, (294937/1000000)⟩⟩, ⟨.polynomial 44, [1, 20], ⟨245, true, (8153/50000)⟩⟩, ⟨.polynomial 31, [2, 20], ⟨145, true, (84259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [29, 2, 23, 17, 18, 36, 33], ⟨569, true, (10019/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [30, 36, 8, 17, 49, 16], ⟨479, true, (58343/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 14, 47, 25, 51, 18], ⟨46, true, (173733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [30, 5, 44, 16, 56, 52], ⟨16, true, (10493/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [31, 6, 45, 17, 31], ⟨246, false, (244279/500000)⟩⟩]
def state9 : List Endpoint := [⟨246, false, (244279/500000)⟩, ⟨16, true, (10493/100000)⟩, ⟨46, true, (173733/1000000)⟩, ⟨479, true, (58343/500000)⟩, ⟨569, true, (10019/50000)⟩, ⟨145, true, (84259/500000)⟩, ⟨245, true, (8153/50000)⟩, ⟨146, true, (294937/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [32, 7, 46, 18, 6, 31], ⟨256, false, (450541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [33, 8, 47, 19, 26, 6], ⟨156, true, (251731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [34, 9, 48, 20, 11, 22], ⟨169, true, (112301/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [34, 1, 49, 13, 35, 8], ⟨146, false, (217981/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [35, 2, 50, 14, 35], ⟨156, false, (435357/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [4, 42, 19, 52, 51, 0], ⟨167, false, (236429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [36, 43, 45, 25, 35, 30, 63], ⟨27, true, (147253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [3, 24, 46, 47, 61, 9], ⟨47, true, (37021/200000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (37021/200000)⟩, ⟨27, true, (147253/1000000)⟩, ⟨167, false, (236429/1000000)⟩, ⟨156, false, (435357/1000000)⟩, ⟨146, false, (217981/500000)⟩, ⟨169, true, (112301/1000000)⟩, ⟨156, true, (251731/1000000)⟩, ⟨256, false, (450541/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [22, 47], ⟨124, true, (724823/1000000)⟩⟩, ⟨.polynomial 0, [46, 26], ⟨125, true, (708787/1000000)⟩⟩, ⟨.polynomial 33, [3, 61, 57], ⟨25, true, (333253/1000000)⟩⟩, ⟨.polynomial 34, [3, 62, 30], ⟨45, true, (390533/1000000)⟩⟩, ⟨.polynomial 1, [46, 4, 52], ⟨17, false, (118721/250000)⟩⟩, ⟨.polynomial 35, [65, 14, 11], ⟨15, true, (449661/1000000)⟩⟩, ⟨.polynomial 36, [66, 63, 18], ⟨59, true, (19319/50000)⟩⟩, ⟨.polynomial 37, [61, 60, 12], ⟨129, true, (298301/1000000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (298301/1000000)⟩, ⟨59, true, (19319/50000)⟩, ⟨15, true, (449661/1000000)⟩, ⟨17, false, (118721/250000)⟩, ⟨45, true, (390533/1000000)⟩, ⟨25, true, (333253/1000000)⟩, ⟨125, true, (708787/1000000)⟩, ⟨124, true, (724823/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [55, 19, 32], ⟨469, true, (157173/500000)⟩⟩, ⟨.polynomial 39, [71, 67, 9, 18, 4], ⟨46, true, (176811/1000000)⟩⟩, ⟨.polynomial 6, [72, 57, 0, 58, 14], ⟨47, true, (92881/500000)⟩⟩, ⟨.polynomial 7, [0, 39, 72, 59, 53], ⟨479, true, (58767/500000)⟩⟩, ⟨.polynomial 10, [11, 58, 4, 25, 51], ⟨149, true, (35051/250000)⟩⟩, ⟨.polynomial 12, [67, 4, 66, 28, 21], ⟨169, true, (5799/50000)⟩⟩, ⟨.polynomial 41, [62, 59, 61, 37, 16], ⟨457, true, (58783/500000)⟩⟩, ⟨.polynomial 14, [34, 75, 66, 12, 69, 78, 56], ⟨236, true, (17159/100000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (17159/100000)⟩, ⟨457, true, (58783/500000)⟩, ⟨169, true, (5799/50000)⟩, ⟨149, true, (35051/250000)⟩, ⟨479, true, (58767/500000)⟩, ⟨47, true, (92881/500000)⟩, ⟨46, true, (176811/1000000)⟩, ⟨469, true, (157173/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (17159/100000)⟩, ⟨457, true, (58783/500000)⟩, ⟨169, true, (5799/50000)⟩, ⟨149, true, (35051/250000)⟩, ⟨479, true, (58767/500000)⟩, ⟨47, true, (92881/500000)⟩, ⟨46, true, (176811/1000000)⟩, ⟨469, true, (157173/500000)⟩, ⟨59, true, (19319/50000)⟩, ⟨15, true, (449661/1000000)⟩, ⟨45, true, (390533/1000000)⟩, ⟨25, true, (333253/1000000)⟩, ⟨125, true, (708787/1000000)⟩, ⟨124, true, (724823/1000000)⟩, ⟨146, false, (217981/500000)⟩, ⟨256, false, (450541/1000000)⟩, ⟨246, false, (244279/500000)⟩, ⟨16, true, (10493/100000)⟩, ⟨146, true, (294937/1000000)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 20, 23, 24, 25, 31, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 15, [13, 42, 18, 11, 36, 10, 23], ⟨246, true, (30609/100000)⟩⟩, ⟨.polynomial 16, [19, 42, 30, 10, 31, 43, 26], ⟨167, true, (112893/1000000)⟩⟩, ⟨.polynomial 42, [31, 10, 6, 44, 9, 43, 27], ⟨679, true, (110287/1000000)⟩⟩, ⟨.polynomial 20, [16, 30, 21, 40, 39, 4, 19], ⟨157, true, (13531/62500)⟩⟩, ⟨.polynomial 21, [23, 2, 17, 44, 52, 33, 28], ⟨267, true, (63317/500000)⟩⟩, ⟨.polynomial 24, [29, 10, 35], ⟨17, false, (474227/1000000)⟩⟩, ⟨.polynomial 26, [23, 46, 4], ⟨17, true, (310823/1000000)⟩⟩, ⟨.polynomial 27, [7, 43, 40], ⟨123, true, (35759/100000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (35759/100000)⟩, ⟨17, true, (310823/1000000)⟩, ⟨17, false, (474227/1000000)⟩, ⟨267, true, (63317/500000)⟩, ⟨157, true, (13531/62500)⟩, ⟨679, true, (110287/1000000)⟩, ⟨167, true, (112893/1000000)⟩, ⟨246, true, (30609/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [45, 3, 35], ⟨256, true, (156317/500000)⟩⟩, ⟨.polynomial 29, [45, 44, 11], ⟨129, true, (15099/50000)⟩⟩, ⟨.polynomial 43, [11, 39, 37], ⟨456, true, (151783/500000)⟩⟩, ⟨.polynomial 30, [41, 40, 9], ⟨146, true, (298893/1000000)⟩⟩, ⟨.polynomial 44, [1, 27], ⟨245, true, (10617/62500)⟩⟩, ⟨.polynomial 31, [2, 27], ⟨145, true, (87099/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [38, 2, 31, 20, 22, 45, 42], ⟨569, true, (41891/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [39, 45, 8, 20, 58, 18], ⟨479, true, (60151/500000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (60151/500000)⟩, ⟨569, true, (41891/200000)⟩, ⟨145, true, (87099/500000)⟩, ⟨245, true, (10617/62500)⟩, ⟨146, true, (298893/1000000)⟩, ⟨456, true, (151783/500000)⟩, ⟨129, true, (15099/50000)⟩, ⟨256, true, (156317/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 14, 56, 33, 60, 21], ⟨46, true, (88601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [39, 5, 53, 16, 65, 61], ⟨16, true, (2107/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [40, 6, 54, 17, 40], ⟨246, false, (242301/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [41, 7, 55, 18, 6, 40], ⟨256, false, (44603/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [42, 8, 56, 19, 32, 6], ⟨156, true, (130093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [43, 9, 57, 20, 11, 24], ⟨169, true, (58927/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [43, 1, 58, 13, 44, 8], ⟨146, false, (216799/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [44, 2, 59, 14, 44], ⟨156, false, (13553/31250)⟩⟩]
def state15 : List Endpoint := [⟨156, false, (13553/31250)⟩, ⟨146, false, (216799/500000)⟩, ⟨169, true, (58927/500000)⟩, ⟨156, true, (130093/500000)⟩, ⟨256, false, (44603/100000)⟩, ⟨246, false, (242301/500000)⟩, ⟨16, true, (2107/20000)⟩, ⟨46, true, (88601/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [4, 51, 19, 61, 60, 0], ⟨167, false, (233449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [45, 52, 54, 26, 44, 36, 72], ⟨27, true, (147999/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [3, 24, 55, 56, 70, 9], ⟨47, true, (186859/1000000)⟩⟩, ⟨.polynomial 32, [22, 56], ⟨124, true, (181621/250000)⟩⟩, ⟨.polynomial 0, [55, 26], ⟨125, true, (712743/1000000)⟩⟩, ⟨.polynomial 33, [3, 70, 66], ⟨25, true, (333999/1000000)⟩⟩, ⟨.polynomial 34, [3, 71, 31], ⟨45, true, (15897/40000)⟩⟩, ⟨.polynomial 1, [55, 4, 61], ⟨17, false, (47313/100000)⟩⟩]
def state16 : List Endpoint := [⟨17, false, (47313/100000)⟩, ⟨45, true, (15897/40000)⟩, ⟨25, true, (333999/1000000)⟩, ⟨125, true, (712743/1000000)⟩, ⟨124, true, (181621/250000)⟩, ⟨47, true, (186859/1000000)⟩, ⟨27, true, (147999/1000000)⟩, ⟨167, false, (233449/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [74, 14, 11], ⟨15, true, (57317/125000)⟩⟩, ⟨.polynomial 36, [75, 72, 18], ⟨59, true, (79091/200000)⟩⟩, ⟨.polynomial 37, [70, 69, 12], ⟨129, true, (151927/500000)⟩⟩, ⟨.polynomial 38, [64, 19, 32], ⟨469, true, (323589/1000000)⟩⟩, ⟨.polynomial 39, [80, 76, 9, 18, 4], ⟨46, true, (89011/500000)⟩⟩, ⟨.polynomial 6, [81, 66, 0, 67, 14], ⟨47, true, (37407/200000)⟩⟩, ⟨.polynomial 7, [0, 41, 81, 68, 62], ⟨479, true, (120539/1000000)⟩⟩, ⟨.polynomial 10, [11, 67, 4, 25, 60], ⟨149, true, (143559/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (143559/1000000)⟩, ⟨479, true, (120539/1000000)⟩, ⟨47, true, (37407/200000)⟩, ⟨46, true, (89011/500000)⟩, ⟨469, true, (323589/1000000)⟩, ⟨129, true, (151927/500000)⟩, ⟨59, true, (79091/200000)⟩, ⟨15, true, (57317/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨149, true, (143559/1000000)⟩, ⟨479, true, (120539/1000000)⟩, ⟨47, true, (37407/200000)⟩, ⟨46, true, (89011/500000)⟩, ⟨469, true, (323589/1000000)⟩, ⟨59, true, (79091/200000)⟩, ⟨15, true, (57317/125000)⟩, ⟨45, true, (15897/40000)⟩, ⟨25, true, (333999/1000000)⟩, ⟨125, true, (712743/1000000)⟩, ⟨124, true, (181621/250000)⟩, ⟨167, false, (233449/1000000)⟩, ⟨146, false, (216799/500000)⟩, ⟨256, false, (44603/100000)⟩, ⟨246, false, (242301/500000)⟩, ⟨16, true, (2107/20000)⟩, ⟨146, true, (298893/1000000)⟩, ⟨123, true, (35759/100000)⟩, ⟨157, true, (13531/62500)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 15, 17, 20, 21, 22, 28, 32, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [36, 4, 35, 16, 14], ⟨169, true, (5973/50000)⟩⟩, ⟨.polynomial 41, [31, 28, 30, 19, 12], ⟨457, true, (24659/200000)⟩⟩, ⟨.polynomial 14, [19, 44, 35, 10, 38, 47, 25], ⟨236, true, (172089/1000000)⟩⟩, ⟨.polynomial 15, [13, 45, 19, 11, 39, 10, 26], ⟨246, true, (309631/1000000)⟩⟩, ⟨.polynomial 16, [20, 45, 33, 10, 34, 46, 29], ⟨167, true, (114623/1000000)⟩⟩, ⟨.polynomial 42, [34, 10, 6, 47, 9, 46, 30], ⟨679, true, (113161/1000000)⟩⟩, ⟨.polynomial 20, [16, 33, 22, 43, 42, 4, 20], ⟨157, true, (220441/1000000)⟩⟩, ⟨.polynomial 21, [26, 2, 17, 47, 55, 36, 31], ⟨267, true, (1988/15625)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (1988/15625)⟩, ⟨157, true, (220441/1000000)⟩, ⟨679, true, (113161/1000000)⟩, ⟨167, true, (114623/1000000)⟩, ⟨246, true, (309631/1000000)⟩, ⟨236, true, (172089/1000000)⟩, ⟨457, true, (24659/200000)⟩, ⟨169, true, (5973/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [32, 10, 38], ⟨17, false, (236477/500000)⟩⟩, ⟨.polynomial 26, [24, 49, 4], ⟨17, true, (312973/1000000)⟩⟩, ⟨.polynomial 27, [7, 46, 43], ⟨123, true, (358089/1000000)⟩⟩, ⟨.polynomial 28, [48, 3, 38], ⟨256, true, (19577/62500)⟩⟩, ⟨.polynomial 29, [48, 47, 11], ⟨129, true, (15273/50000)⟩⟩, ⟨.polynomial 43, [11, 42, 40], ⟨456, true, (61859/200000)⟩⟩, ⟨.polynomial 30, [44, 43, 9], ⟨146, true, (300623/1000000)⟩⟩, ⟨.polynomial 44, [1, 28], ⟨245, true, (174441/1000000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (174441/1000000)⟩, ⟨146, true, (300623/1000000)⟩, ⟨456, true, (61859/200000)⟩, ⟨129, true, (15273/50000)⟩, ⟨256, true, (19577/62500)⟩, ⟨123, true, (358089/1000000)⟩, ⟨17, true, (312973/1000000)⟩, ⟨17, false, (236477/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [2, 28], ⟨145, true, (891/5000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [41, 2, 32, 20, 22, 48, 45], ⟨569, true, (26719/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [42, 48, 8, 20, 61, 18], ⟨479, true, (121373/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 14, 59, 34, 63, 21], ⟨46, true, (178127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [42, 5, 56, 16, 68, 64], ⟨16, true, (52767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [43, 6, 57, 17, 43], ⟨246, false, (60359/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [44, 7, 58, 18, 6, 43], ⟨256, false, (27743/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [45, 8, 59, 19, 32, 6], ⟨156, true, (131683/500000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (131683/500000)⟩, ⟨256, false, (27743/62500)⟩, ⟨246, false, (60359/125000)⟩, ⟨16, true, (52767/500000)⟩, ⟨46, true, (178127/1000000)⟩, ⟨479, true, (121373/1000000)⟩, ⟨569, true, (26719/125000)⟩, ⟨145, true, (891/5000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [46, 9, 60, 20, 11, 24], ⟨169, true, (3/25)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [46, 1, 61, 13, 47, 8], ⟨146, false, (43253/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [47, 2, 62, 14, 47], ⟨156, false, (216549/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [4, 54, 19, 64, 63, 0], ⟨167, false, (46427/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [48, 55, 57, 26, 47, 36, 75], ⟨27, true, (4629/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [3, 24, 58, 59, 73, 9], ⟨47, true, (187519/1000000)⟩⟩, ⟨.polynomial 32, [22, 59], ⟨124, true, (363541/500000)⟩⟩, ⟨.polynomial 0, [58, 26], ⟨125, true, (714473/1000000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (714473/1000000)⟩, ⟨124, true, (363541/500000)⟩, ⟨47, true, (187519/1000000)⟩, ⟨27, true, (4629/31250)⟩, ⟨167, false, (46427/200000)⟩, ⟨156, false, (216549/500000)⟩, ⟨146, false, (43253/100000)⟩, ⟨169, true, (3/25)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [3, 73, 69], ⟨25, true, (20883/62500)⟩⟩, ⟨.polynomial 34, [3, 74, 31], ⟨45, true, (201907/500000)⟩⟩, ⟨.polynomial 1, [58, 4, 64], ⟨17, false, (47247/100000)⟩⟩, ⟨.polynomial 35, [77, 14, 11], ⟨15, true, (4619/10000)⟩⟩, ⟨.polynomial 36, [78, 75, 18], ⟨59, true, (49969/125000)⟩⟩, ⟨.polynomial 37, [73, 72, 12], ⟨129, true, (153/500)⟩⟩, ⟨.polynomial 38, [67, 19, 32], ⟨469, true, (163767/500000)⟩⟩, ⟨.polynomial 39, [83, 79, 9, 18, 4], ⟨46, true, (17849/100000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (17849/100000)⟩, ⟨469, true, (163767/500000)⟩, ⟨129, true, (153/500)⟩, ⟨59, true, (49969/125000)⟩, ⟨15, true, (4619/10000)⟩, ⟨17, false, (47247/100000)⟩, ⟨45, true, (201907/500000)⟩, ⟨25, true, (20883/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨46, true, (17849/100000)⟩, ⟨469, true, (163767/500000)⟩, ⟨129, true, (153/500)⟩, ⟨59, true, (49969/125000)⟩, ⟨15, true, (4619/10000)⟩, ⟨45, true, (201907/500000)⟩, ⟨25, true, (20883/62500)⟩, ⟨125, true, (714473/1000000)⟩, ⟨124, true, (363541/500000)⟩, ⟨167, false, (46427/200000)⟩, ⟨146, false, (43253/100000)⟩, ⟨256, false, (27743/62500)⟩, ⟨246, false, (60359/125000)⟩, ⟨16, true, (52767/500000)⟩, ⟨145, true, (891/5000)⟩, ⟨146, true, (300623/1000000)⟩, ⟨456, true, (61859/200000)⟩, ⟨123, true, (358089/1000000)⟩, ⟨157, true, (220441/1000000)⟩, ⟨149, true, (143559/1000000)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 17, 18, 19, 23, 25, 26, 29, 33, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [45, 30, 0, 31, 10], ⟨47, true, (187597/1000000)⟩⟩, ⟨.polynomial 7, [0, 20, 45, 32, 26], ⟨479, true, (3037/25000)⟩⟩, ⟨.polynomial 10, [10, 31, 4, 16, 24], ⟨149, true, (14553/100000)⟩⟩, ⟨.polynomial 12, [40, 4, 39, 18, 15], ⟨169, true, (120981/1000000)⟩⟩, ⟨.polynomial 41, [35, 32, 34, 22, 13], ⟨457, true, (125573/1000000)⟩⟩, ⟨.polynomial 14, [22, 48, 39, 11, 42, 51, 29], ⟨236, true, (172177/1000000)⟩⟩, ⟨.polynomial 15, [14, 49, 21, 12, 43, 11, 30], ⟨246, true, (6231/20000)⟩⟩, ⟨.polynomial 16, [22, 49, 37, 11, 38, 50, 33], ⟨167, true, (115309/1000000)⟩⟩]
def state23 : List Endpoint := [⟨167, true, (115309/1000000)⟩, ⟨246, true, (6231/20000)⟩, ⟨236, true, (172177/1000000)⟩, ⟨457, true, (125573/1000000)⟩, ⟨169, true, (120981/1000000)⟩, ⟨149, true, (14553/100000)⟩, ⟨479, true, (3037/25000)⟩, ⟨47, true, (187597/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [38, 11, 6, 51, 9, 50, 34], ⟨679, true, (57199/500000)⟩⟩, ⟨.polynomial 20, [17, 37, 24, 47, 46, 4, 21], ⟨157, true, (111059/500000)⟩⟩, ⟨.polynomial 21, [30, 2, 18, 51, 59, 40, 35], ⟨267, true, (63731/500000)⟩⟩, ⟨.polynomial 24, [36, 10, 42], ⟨17, false, (59049/125000)⟩⟩, ⟨.polynomial 26, [25, 53, 4], ⟨17, true, (313843/1000000)⟩⟩, ⟨.polynomial 27, [7, 50, 47], ⟨123, true, (358177/1000000)⟩⟩, ⟨.polynomial 45, [7, 25, 30], ⟨245, true, (176957/1000000)⟩⟩, ⟨.polynomial 46, [37, 53, 5], ⟨127, false, (131053/250000)⟩⟩]
def state24 : List Endpoint := [⟨127, false, (131053/250000)⟩, ⟨245, true, (176957/1000000)⟩, ⟨123, true, (358177/1000000)⟩, ⟨17, true, (313843/1000000)⟩, ⟨17, false, (59049/125000)⟩, ⟨267, true, (63731/500000)⟩, ⟨157, true, (111059/500000)⟩, ⟨679, true, (57199/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [54, 5, 44], ⟨256, true, (156731/500000)⟩⟩, ⟨.polynomial 29, [54, 53, 13], ⟨129, true, (306981/1000000)⟩⟩, ⟨.polynomial 43, [13, 48, 46], ⟨456, true, (311573/1000000)⟩⟩, ⟨.polynomial 30, [50, 49, 11], ⟨146, true, (301309/1000000)⟩⟩, ⟨.polynomial 31, [1, 30], ⟨145, true, (89919/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [46, 1, 34, 21, 24, 53, 50], ⟨569, true, (215747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [47, 53, 9, 21, 66, 19], ⟨479, true, (121971/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [11, 15, 64, 36, 68, 22], ⟨46, true, (178537/1000000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (178537/1000000)⟩, ⟨479, true, (121971/1000000)⟩, ⟨569, true, (215747/1000000)⟩, ⟨145, true, (89919/500000)⟩, ⟨146, true, (301309/1000000)⟩, ⟨456, true, (311573/1000000)⟩, ⟨129, true, (306981/1000000)⟩, ⟨256, true, (156731/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [47, 4, 61, 17, 73, 69], ⟨16, true, (52803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [48, 5, 62, 18, 48], ⟨246, false, (241093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [49, 6, 63, 19, 11, 48], ⟨256, false, (110741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [50, 7, 64, 20, 34, 6], ⟨156, true, (264693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [50, 0, 65, 11, 51, 7], ⟨146, false, (108027/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [51, 1, 66, 12, 51], ⟨156, false, (108217/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [3, 58, 19, 68, 67, 0], ⟨167, false, (231583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [52, 59, 61, 26, 51, 37, 79], ⟨27, true, (2963/20000)⟩⟩]
def state26 : List Endpoint := [⟨27, true, (2963/20000)⟩, ⟨167, false, (231583/1000000)⟩, ⟨156, false, (108217/250000)⟩, ⟨146, false, (108027/250000)⟩, ⟨156, true, (264693/1000000)⟩, ⟨256, false, (110741/250000)⟩, ⟨246, false, (241093/500000)⟩, ⟨16, true, (52803/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [3, 24, 62, 63, 77, 8], ⟨47, true, (18779/100000)⟩⟩, ⟨.polynomial 32, [22, 63], ⟨124, true, (45457/62500)⟩⟩, ⟨.polynomial 0, [62, 26], ⟨125, true, (715159/1000000)⟩⟩, ⟨.polynomial 33, [3, 77, 73], ⟨25, true, (6683/20000)⟩⟩, ⟨.polynomial 34, [3, 78, 31], ⟨45, true, (406363/1000000)⟩⟩, ⟨.polynomial 1, [62, 4, 68], ⟨17, false, (472199/1000000)⟩⟩, ⟨.polynomial 35, [81, 13, 10], ⟨15, true, (463299/1000000)⟩⟩, ⟨.polynomial 36, [82, 79, 17], ⟨59, true, (401747/1000000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (401747/1000000)⟩, ⟨15, true, (463299/1000000)⟩, ⟨17, false, (472199/1000000)⟩, ⟨45, true, (406363/1000000)⟩, ⟨25, true, (6683/20000)⟩, ⟨125, true, (715159/1000000)⟩, ⟨124, true, (45457/62500)⟩, ⟨47, true, (18779/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨59, true, (401747/1000000)⟩, ⟨15, true, (463299/1000000)⟩, ⟨17, false, (472199/1000000)⟩, ⟨45, true, (406363/1000000)⟩, ⟨25, true, (6683/20000)⟩, ⟨125, true, (715159/1000000)⟩, ⟨124, true, (45457/62500)⟩, ⟨47, true, (18779/100000)⟩, ⟨167, false, (231583/1000000)⟩, ⟨146, false, (108027/250000)⟩, ⟨256, false, (110741/250000)⟩, ⟨246, false, (241093/500000)⟩, ⟨16, true, (52803/500000)⟩, ⟨479, true, (121971/1000000)⟩, ⟨145, true, (89919/500000)⟩, ⟨146, true, (301309/1000000)⟩, ⟨456, true, (311573/1000000)⟩, ⟨129, true, (306981/1000000)⟩, ⟨127, false, (131053/250000)⟩, ⟨123, true, (358177/1000000)⟩, ⟨157, true, (111059/500000)⟩, ⟨679, true, (57199/500000)⟩, ⟨149, true, (14553/100000)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 21, 22, 24, 26, 30, 31, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [33, 13, 21], ⟨469, true, (329369/1000000)⟩⟩, ⟨.polynomial 39, [49, 45, 8, 13, 3], ⟨46, true, (89341/500000)⟩⟩, ⟨.polynomial 6, [50, 35, 0, 36, 11], ⟨47, true, (93911/500000)⟩⟩, ⟨.polynomial 7, [0, 25, 50, 37, 31], ⟨479, true, (61007/500000)⟩⟩, ⟨.polynomial 10, [10, 36, 21, 18, 29], ⟨149, true, (146363/1000000)⟩⟩, ⟨.polynomial 12, [45, 4, 44, 20, 16], ⟨169, true, (121639/1000000)⟩⟩, ⟨.polynomial 41, [40, 37, 39, 26, 14], ⟨457, true, (63273/500000)⟩⟩, ⟨.polynomial 14, [26, 53, 44, 11, 47, 56, 34], ⟨236, true, (172193/1000000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (172193/1000000)⟩, ⟨457, true, (63273/500000)⟩, ⟨169, true, (121639/1000000)⟩, ⟨149, true, (146363/1000000)⟩, ⟨479, true, (61007/500000)⟩, ⟨47, true, (93911/500000)⟩, ⟨46, true, (89341/500000)⟩, ⟨469, true, (329369/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [14, 54, 23, 12, 48, 11, 35], ⟨246, true, (312299/1000000)⟩⟩, ⟨.polynomial 16, [24, 54, 42, 10, 43, 55, 38], ⟨167, true, (11559/100000)⟩⟩, ⟨.polynomial 42, [43, 10, 6, 56, 9, 55, 39], ⟨679, true, (114987/1000000)⟩⟩, ⟨.polynomial 47, [44, 63, 55, 17, 8, 51, 29], ⟨46, true, (44713/250000)⟩⟩, ⟨.polynomial 20, [18, 43, 27, 53, 52, 5, 23], ⟨157, true, (111399/500000)⟩⟩, ⟨.polynomial 21, [36, 3, 19, 57, 65, 46, 41], ⟨267, true, (63777/500000)⟩⟩, ⟨.polynomial 26, [26, 58, 4], ⟨17, true, (78549/250000)⟩⟩, ⟨.polynomial 27, [7, 55, 52], ⟨123, true, (358193/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (358193/1000000)⟩, ⟨17, true, (78549/250000)⟩, ⟨267, true, (63777/500000)⟩, ⟨157, true, (111399/500000)⟩, ⟨46, true, (44713/250000)⟩, ⟨679, true, (114987/1000000)⟩, ⟨167, true, (11559/100000)⟩, ⟨246, true, (312299/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [7, 26, 32], ⟨245, true, (45227/250000)⟩⟩, ⟨.polynomial 46, [42, 58, 4], ⟨127, false, (130883/250000)⟩⟩, ⟨.polynomial 28, [59, 4, 49], ⟨256, true, (156777/500000)⟩⟩, ⟨.polynomial 29, [59, 58, 13], ⟨129, true, (307639/1000000)⟩⟩, ⟨.polynomial 43, [13, 53, 51], ⟨456, true, (156273/500000)⟩⟩, ⟨.polynomial 30, [55, 54, 11], ⟨146, true, (30159/100000)⟩⟩, ⟨.polynomial 31, [1, 31], ⟨145, true, (11283/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [51, 1, 35, 11, 23, 58, 55], ⟨569, true, (10833/50000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (10833/50000)⟩, ⟨145, true, (11283/62500)⟩, ⟨146, true, (30159/100000)⟩, ⟨456, true, (156273/500000)⟩, ⟨129, true, (307639/1000000)⟩, ⟨256, true, (156777/500000)⟩, ⟨127, false, (130883/250000)⟩, ⟨245, true, (45227/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [52, 58, 9, 21, 71, 19], ⟨479, true, (61111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [51, 3, 65, 16, 77, 73], ⟨16, true, (26409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [52, 4, 66, 17, 52], ⟨246, false, (96381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [53, 5, 67, 18, 10, 52], ⟨256, false, (110569/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [54, 6, 68, 19, 33, 5], ⟨156, true, (265231/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [54, 0, 69, 10, 55, 6], ⟨146, false, (6749/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [55, 1, 70, 11, 55], ⟨156, false, (54097/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [3, 62, 17, 72, 71, 0], ⟨167, false, (14451/62500)⟩⟩]
def state31 : List Endpoint := [⟨167, false, (14451/62500)⟩, ⟨156, false, (54097/125000)⟩, ⟨146, false, (6749/15625)⟩, ⟨156, true, (265231/1000000)⟩, ⟨256, false, (110569/250000)⟩, ⟨246, false, (96381/200000)⟩, ⟨16, true, (26409/250000)⟩, ⟨479, true, (61111/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, false, (14451/62500)⟩, ⟨146, false, (6749/15625)⟩, ⟨156, true, (265231/1000000)⟩, ⟨256, false, (110569/250000)⟩, ⟨246, false, (96381/200000)⟩, ⟨16, true, (26409/250000)⟩, ⟨479, true, (61111/500000)⟩, ⟨569, true, (10833/50000)⟩, ⟨145, true, (11283/62500)⟩, ⟨146, true, (30159/100000)⟩, ⟨456, true, (156273/500000)⟩, ⟨129, true, (307639/1000000)⟩, ⟨127, false, (130883/250000)⟩, ⟨123, true, (358193/1000000)⟩, ⟨267, true, (63777/500000)⟩, ⟨157, true, (111399/500000)⟩, ⟨46, true, (44713/250000)⟩, ⟨679, true, (114987/1000000)⟩, ⟨167, true, (11559/100000)⟩, ⟨457, true, (63273/500000)⟩, ⟨149, true, (146363/1000000)⟩, ⟨25, true, (6683/20000)⟩, ⟨24, true, (42733/250000)⟩, ⟨456, false, (371374867742899/690250000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 25, 27, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [23, 30, 32, 19, 22, 21, 50], ⟨27, true, (74077/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [2, 19, 33, 34, 48, 17], ⟨47, true, (187933/1000000)⟩⟩, ⟨.polynomial 32, [16, 34], ⟨124, true, (181851/250000)⟩⟩, ⟨.polynomial 0, [33, 21], ⟨125, true, (8943/12500)⟩⟩, ⟨.polynomial 33, [3, 48, 44], ⟨25, true, (167077/500000)⟩⟩, ⟨.polynomial 34, [3, 49, 24], ⟨45, true, (407479/1000000)⟩⟩, ⟨.polynomial 35, [51, 11, 8], ⟨15, true, (463867/1000000)⟩⟩, ⟨.polynomial 36, [52, 49, 14], ⟨59, true, (20133/50000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (20133/50000)⟩, ⟨15, true, (463867/1000000)⟩, ⟨45, true, (407479/1000000)⟩, ⟨25, true, (167077/500000)⟩, ⟨125, true, (8943/12500)⟩, ⟨124, true, (181851/250000)⟩, ⟨47, true, (187933/1000000)⟩, ⟨27, true, (74077/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [40, 14, 25], ⟨469, true, (330209/1000000)⟩⟩, ⟨.polynomial 7, [7, 29, 55, 42, 36], ⟨479, true, (30561/250000)⟩⟩, ⟨.polynomial 10, [7, 41, 21, 18, 34], ⟨149, true, (146767/1000000)⟩⟩, ⟨.polynomial 12, [50, 2, 49, 20, 15], ⟨169, true, (121927/1000000)⟩⟩, ⟨.polynomial 41, [45, 42, 44, 27, 12], ⟨457, true, (6351/50000)⟩⟩, ⟨.polynomial 14, [26, 58, 49, 8, 52, 61, 39], ⟨236, true, (43049/250000)⟩⟩, ⟨.polynomial 15, [11, 59, 23, 9, 53, 8, 40], ⟨246, true, (312613/1000000)⟩⟩, ⟨.polynomial 16, [24, 59, 47, 8, 48, 60, 43], ⟨167, true, (23141/200000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (23141/200000)⟩, ⟨246, true, (312613/1000000)⟩, ⟨236, true, (43049/250000)⟩, ⟨457, true, (6351/50000)⟩, ⟨169, true, (121927/1000000)⟩, ⟨149, true, (146767/1000000)⟩, ⟨479, true, (30561/250000)⟩, ⟨469, true, (330209/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [48, 8, 6, 61, 7, 60, 44], ⟨679, true, (57627/500000)⟩⟩, ⟨.polynomial 47, [49, 68, 60, 14, 15, 56, 29], ⟨46, true, (2239/12500)⟩⟩, ⟨.polynomial 20, [15, 48, 27, 58, 57, 5, 22], ⟨157, true, (55773/250000)⟩⟩, ⟨.polynomial 21, [41, 3, 16, 62, 70, 51, 46], ⟨267, true, (15949/125000)⟩⟩, ⟨.polynomial 26, [25, 63, 4], ⟨17, true, (314341/1000000)⟩⟩, ⟨.polynomial 27, [7, 60, 57], ⟨123, true, (89549/250000)⟩⟩, ⟨.polynomial 45, [7, 25, 32], ⟨245, true, (182883/1000000)⟩⟩, ⟨.polynomial 46, [47, 63, 4], ⟨127, false, (261619/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, false, (261619/500000)⟩, ⟨245, true, (182883/1000000)⟩, ⟨123, true, (89549/250000)⟩, ⟨17, true, (314341/1000000)⟩, ⟨267, true, (15949/125000)⟩, ⟨157, true, (55773/250000)⟩, ⟨46, true, (2239/12500)⟩, ⟨679, true, (57627/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [64, 4, 54], ⟨256, true, (39199/125000)⟩⟩, ⟨.polynomial 29, [64, 63, 13], ⟨129, true, (307927/1000000)⟩⟩, ⟨.polynomial 43, [13, 58, 56], ⟨456, true, (15651/50000)⟩⟩, ⟨.polynomial 30, [60, 59, 11], ⟨146, true, (60341/200000)⟩⟩, ⟨.polynomial 31, [1, 29], ⟨145, true, (36171/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [56, 1, 34, 11, 21, 63, 60], ⟨569, true, (217073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [57, 63, 9, 28, 76, 19], ⟨479, true, (24469/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [56, 3, 70, 16, 82, 78], ⟨16, true, (6603/62500)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (6603/62500)⟩, ⟨479, true, (24469/200000)⟩, ⟨569, true, (217073/1000000)⟩, ⟨145, true, (36171/200000)⟩, ⟨146, true, (60341/200000)⟩, ⟨456, true, (15651/50000)⟩, ⟨129, true, (307927/1000000)⟩, ⟨256, true, (39199/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (6603/62500)⟩, ⟨479, true, (24469/200000)⟩, ⟨569, true, (217073/1000000)⟩, ⟨145, true, (36171/200000)⟩, ⟨146, true, (60341/200000)⟩, ⟨456, true, (15651/50000)⟩, ⟨129, true, (307927/1000000)⟩, ⟨256, true, (39199/125000)⟩, ⟨127, false, (261619/500000)⟩, ⟨245, true, (182883/1000000)⟩, ⟨123, true, (89549/250000)⟩, ⟨267, true, (15949/125000)⟩, ⟨157, true, (55773/250000)⟩, ⟨46, true, (2239/12500)⟩, ⟨679, true, (57627/500000)⟩, ⟨167, true, (23141/200000)⟩, ⟨246, true, (312613/1000000)⟩, ⟨457, true, (6351/50000)⟩, ⟨149, true, (146767/1000000)⟩, ⟨25, true, (167077/500000)⟩, ⟨125, true, (8943/12500)⟩, ⟨24, true, (42733/250000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 27, 28, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [23, 4, 37, 16, 23], ⟨246, false, (48179/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [24, 5, 38, 17, 10, 23], ⟨256, false, (110489/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [25, 6, 39, 18, 22, 5], ⟨156, true, (16591/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [25, 0, 40, 10, 26, 6], ⟨146, false, (21593/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [26, 1, 41, 11, 26], ⟨156, false, (216369/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [3, 33, 16, 43, 42, 0], ⟨167, false, (28881/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [2, 21, 36, 37, 51, 19], ⟨47, true, (23503/125000)⟩⟩, ⟨.polynomial 32, [18, 37], ⟨124, true, (363721/500000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (363721/500000)⟩, ⟨47, true, (23503/125000)⟩, ⟨167, false, (28881/125000)⟩, ⟨156, false, (216369/500000)⟩, ⟨146, false, (21593/50000)⟩, ⟨156, true, (16591/62500)⟩, ⟨256, false, (110489/250000)⟩, ⟨246, false, (48179/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 0, [36, 23], ⟨125, true, (143111/200000)⟩⟩, ⟨.polynomial 34, [2, 51, 26], ⟨45, true, (102011/250000)⟩⟩, ⟨.polynomial 35, [53, 10, 7], ⟨15, true, (58013/125000)⟩⟩, ⟨.polynomial 36, [54, 51, 13], ⟨59, true, (403073/1000000)⟩⟩, ⟨.polynomial 38, [42, 13, 26], ⟨469, true, (330599/1000000)⟩⟩, ⟨.polynomial 7, [6, 31, 57, 44, 38], ⟨479, true, (61181/500000)⟩⟩, ⟨.polynomial 10, [6, 43, 20, 17, 36], ⟨149, true, (146953/1000000)⟩⟩, ⟨.polynomial 12, [52, 2, 51, 19, 14], ⟨169, true, (122053/1000000)⟩⟩]
def state37 : List Endpoint := [⟨169, true, (122053/1000000)⟩, ⟨149, true, (146953/1000000)⟩, ⟨479, true, (61181/500000)⟩, ⟨469, true, (330599/1000000)⟩, ⟨59, true, (403073/1000000)⟩, ⟨15, true, (58013/125000)⟩, ⟨45, true, (102011/250000)⟩, ⟨125, true, (143111/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 41, [47, 44, 46, 28, 10], ⟨457, true, (127231/1000000)⟩⟩, ⟨.polynomial 15, [9, 60, 21, 36, 54, 7, 41], ⟨246, true, (78189/250000)⟩⟩, ⟨.polynomial 16, [22, 60, 48, 7, 49, 61, 44], ⟨167, true, (14469/125000)⟩⟩, ⟨.polynomial 42, [49, 7, 5, 62, 6, 61, 45], ⟨679, true, (57689/500000)⟩⟩, ⟨.polynomial 47, [50, 67, 61, 12, 13, 57, 28], ⟨46, true, (44811/250000)⟩⟩, ⟨.polynomial 20, [13, 49, 25, 59, 58, 4, 20], ⟨157, true, (44643/200000)⟩⟩, ⟨.polynomial 21, [43, 3, 14, 63, 69, 52, 47], ⟨267, true, (127607/1000000)⟩⟩, ⟨.polynomial 26, [23, 64, 4], ⟨17, true, (393/1250)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (393/1250)⟩, ⟨267, true, (127607/1000000)⟩, ⟨157, true, (44643/200000)⟩, ⟨46, true, (44811/250000)⟩, ⟨679, true, (57689/500000)⟩, ⟨167, true, (14469/125000)⟩, ⟨246, true, (78189/250000)⟩, ⟨457, true, (127231/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [6, 22, 29], ⟨245, true, (9191/50000)⟩⟩, ⟨.polynomial 46, [47, 63, 3], ⟨127, false, (104623/200000)⟩⟩, ⟨.polynomial 28, [64, 3, 54], ⟨256, true, (313607/1000000)⟩⟩, ⟨.polynomial 29, [64, 63, 11], ⟨129, true, (308053/1000000)⟩⟩, ⟨.polynomial 43, [11, 58, 56], ⟨456, true, (313231/1000000)⟩⟩, ⟨.polynomial 30, [60, 59, 10], ⟨146, true, (37719/125000)⟩⟩, ⟨.polynomial 31, [1, 26], ⟨145, true, (181/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [56, 1, 31, 10, 19, 63, 60], ⟨569, true, (108629/500000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (108629/500000)⟩, ⟨145, true, (181/1000)⟩, ⟨146, true, (37719/125000)⟩, ⟨456, true, (313231/1000000)⟩, ⟨129, true, (308053/1000000)⟩, ⟨256, true, (313607/1000000)⟩, ⟨127, false, (104623/200000)⟩, ⟨245, true, (9191/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨569, true, (108629/500000)⟩, ⟨145, true, (181/1000)⟩, ⟨146, true, (37719/125000)⟩, ⟨456, true, (313231/1000000)⟩, ⟨129, true, (308053/1000000)⟩, ⟨256, true, (313607/1000000)⟩, ⟨127, false, (104623/200000)⟩, ⟨245, true, (9191/50000)⟩, ⟨17, true, (393/1250)⟩, ⟨267, true, (127607/1000000)⟩, ⟨157, true, (44643/200000)⟩, ⟨46, true, (44811/250000)⟩, ⟨679, true, (57689/500000)⟩, ⟨167, true, (14469/125000)⟩, ⟨246, true, (78189/250000)⟩, ⟨457, true, (127231/1000000)⟩, ⟨149, true, (146953/1000000)⟩, ⟨125, true, (143111/200000)⟩, ⟨47, true, (23503/125000)⟩, ⟨123, true, (89549/250000)⟩, ⟨25, true, (167077/500000)⟩, ⟨24, true, (42733/250000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 23, 25, 42, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [25, 31, 8, 18, 44, 16], ⟨479, true, (122409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [24, 3, 38, 15, 48, 46], ⟨16, true, (105653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [25, 4, 39, 16, 25], ⟨246, false, (481743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [26, 5, 40, 17, 10, 25], ⟨256, false, (110453/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [27, 6, 41, 18, 21, 5], ⟨156, true, (5311/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [27, 0, 42, 10, 28, 6], ⟨146, false, (107957/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [28, 1, 43, 11, 28], ⟨156, false, (432723/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [3, 35, 16, 45, 44, 0], ⟨167, false, (115487/500000)⟩⟩]
def state40 : List Endpoint := [⟨167, false, (115487/500000)⟩, ⟨156, false, (432723/1000000)⟩, ⟨146, false, (107957/250000)⟩, ⟨156, true, (5311/20000)⟩, ⟨256, false, (110453/250000)⟩, ⟨246, false, (481743/1000000)⟩, ⟨16, true, (105653/1000000)⟩, ⟨479, true, (122409/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [2, 21, 38, 39, 53, 19], ⟨47, true, (5877/31250)⟩⟩, ⟨.polynomial 32, [18, 39], ⟨124, true, (727457/1000000)⟩⟩, ⟨.polynomial 0, [38, 23], ⟨125, true, (357801/500000)⟩⟩, ⟨.polynomial 34, [2, 53, 26], ⟨45, true, (81659/200000)⟩⟩, ⟨.polynomial 35, [55, 10, 7], ⟨15, true, (464203/1000000)⟩⟩, ⟨.polynomial 36, [56, 53, 13], ⟨59, true, (201629/500000)⟩⟩, ⟨.polynomial 38, [44, 13, 26], ⟨469, true, (330787/1000000)⟩⟩, ⟨.polynomial 7, [6, 31, 59, 46, 40], ⟨479, true, (122417/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (122417/1000000)⟩, ⟨469, true, (330787/1000000)⟩, ⟨59, true, (201629/500000)⟩, ⟨15, true, (464203/1000000)⟩, ⟨45, true, (81659/200000)⟩, ⟨125, true, (357801/500000)⟩, ⟨124, true, (727457/1000000)⟩, ⟨47, true, (5877/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 10, [6, 45, 20, 17, 38], ⟨149, true, (29407/200000)⟩⟩, ⟨.polynomial 41, [48, 45, 47, 27, 9], ⟨457, true, (127321/1000000)⟩⟩, ⟨.polynomial 15, [8, 61, 20, 38, 55, 6, 42], ⟨246, true, (312817/1000000)⟩⟩, ⟨.polynomial 16, [21, 61, 49, 6, 50, 62, 45], ⟨167, true, (28943/250000)⟩⟩, ⟨.polynomial 42, [50, 6, 4, 63, 5, 62, 46], ⟨679, true, (28859/250000)⟩⟩, ⟨.polynomial 47, [51, 68, 62, 11, 12, 58, 27], ⟨46, true, (5603/31250)⟩⟩, ⟨.polynomial 20, [12, 50, 24, 60, 59, 4, 19], ⟨157, true, (111633/500000)⟩⟩, ⟨.polynomial 21, [44, 3, 13, 64, 70, 53, 48], ⟨267, true, (127613/1000000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (127613/1000000)⟩, ⟨157, true, (111633/500000)⟩, ⟨46, true, (5603/31250)⟩, ⟨679, true, (28859/250000)⟩, ⟨167, true, (28943/250000)⟩, ⟨246, true, (312817/1000000)⟩, ⟨457, true, (127321/1000000)⟩, ⟨149, true, (29407/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 26, [22, 65, 4], ⟨17, true, (12577/40000)⟩⟩, ⟨.polynomial 45, [6, 21, 28], ⟨245, true, (46059/250000)⟩⟩, ⟨.polynomial 46, [48, 64, 3], ⟨127, false, (65383/125000)⟩⟩, ⟨.polynomial 28, [65, 3, 55], ⟨256, true, (313613/1000000)⟩⟩, ⟨.polynomial 43, [10, 58, 56], ⟨456, true, (313321/1000000)⟩⟩, ⟨.polynomial 30, [60, 59, 9], ⟨146, true, (75443/250000)⟩⟩, ⟨.polynomial 31, [1, 24], ⟨145, true, (90531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [56, 1, 29, 9, 17, 63, 60], ⟨569, true, (10867/50000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (10867/50000)⟩, ⟨145, true, (90531/500000)⟩, ⟨146, true, (75443/250000)⟩, ⟨456, true, (313321/1000000)⟩, ⟨256, true, (313613/1000000)⟩, ⟨127, false, (65383/125000)⟩, ⟨245, true, (46059/250000)⟩, ⟨17, true, (12577/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨569, true, (10867/50000)⟩, ⟨145, true, (90531/500000)⟩, ⟨146, true, (75443/250000)⟩, ⟨256, true, (313613/1000000)⟩, ⟨127, false, (65383/125000)⟩, ⟨245, true, (46059/250000)⟩, ⟨17, true, (12577/40000)⟩, ⟨267, true, (127613/1000000)⟩, ⟨157, true, (111633/500000)⟩, ⟨46, true, (5603/31250)⟩, ⟨679, true, (28859/250000)⟩, ⟨167, true, (28943/250000)⟩, ⟨246, true, (312817/1000000)⟩, ⟨457, true, (127321/1000000)⟩, ⟨149, true, (29407/200000)⟩, ⟨125, true, (357801/500000)⟩, ⟨47, true, (5877/31250)⟩, ⟨123, true, (89549/250000)⟩, ⟨25, true, (167077/500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 23, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [22, 28, 6, 16, 41, 14], ⟨479, true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [21, 3, 35, 13, 45, 43], ⟨16, true, (21131/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [22, 4, 36, 14, 22], ⟨246, false, (481723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [23, 5, 37, 15, 8, 22], ⟨256, false, (441749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [24, 6, 38, 16, 19, 5], ⟨156, true, (265589/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [24, 0, 39, 8, 25, 6], ⟨146, false, (86363/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [25, 1, 40, 9, 25], ⟨156, false, (432717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,6, true⟩, [3, 32, 14, 42, 41, 0], ⟨167, false, (230941/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, false, (230941/1000000)⟩, ⟨156, false, (432717/1000000)⟩, ⟨146, false, (86363/200000)⟩, ⟨156, true, (265589/1000000)⟩, ⟨256, false, (441749/1000000)⟩, ⟨246, false, (481723/1000000)⟩, ⟨16, true, (21131/200000)⟩, ⟨479, true, (122437/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [2, 19, 35, 36, 50, 17], ⟨47, true, (188081/1000000)⟩⟩, ⟨.polynomial 32, [16, 36], ⟨124, true, (727463/1000000)⟩⟩, ⟨.polynomial 0, [35, 21], ⟨125, true, (357811/500000)⟩⟩, ⟨.polynomial 34, [2, 50, 24], ⟨45, true, (204201/500000)⟩⟩, ⟨.polynomial 1, [34, 3, 40], ⟨17, false, (117977/250000)⟩⟩, ⟨.polynomial 35, [53, 11, 8], ⟨15, true, (116061/250000)⟩⟩, ⟨.polynomial 36, [54, 51, 14], ⟨59, true, (20167/50000)⟩⟩, ⟨.polynomial 38, [42, 14, 25], ⟨469, true, (330873/1000000)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (330873/1000000)⟩, ⟨59, true, (20167/50000)⟩, ⟨15, true, (116061/250000)⟩, ⟨17, false, (117977/250000)⟩, ⟨45, true, (204201/500000)⟩, ⟨125, true, (357811/500000)⟩, ⟨124, true, (727463/1000000)⟩, ⟨47, true, (188081/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 7, [7, 30, 57, 44, 38], ⟨479, true, (3061/25000)⟩⟩, ⟨.polynomial 48, [6, 19, 51, 18, 37], ⟨156, true, (66399/250000)⟩⟩, ⟨.polynomial 12, [52, 2, 51, 20, 15], ⟨169, true, (15267/125000)⟩⟩, ⟨.polynomial 41, [47, 44, 46, 27, 11], ⟨457, true, (398/3125)⟩⟩, ⟨.polynomial 15, [10, 60, 22, 38, 54, 8, 41], ⟨246, true, (78211/250000)⟩⟩, ⟨.polynomial 16, [23, 60, 48, 7, 49, 61, 44], ⟨167, true, (5789/50000)⟩⟩, ⟨.polynomial 42, [49, 7, 5, 62, 6, 61, 45], ⟨679, true, (115461/1000000)⟩⟩, ⟨.polynomial 47, [50, 67, 61, 13, 14, 57, 27], ⟨46, true, (179317/1000000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (179317/1000000)⟩, ⟨679, true, (115461/1000000)⟩, ⟨167, true, (5789/50000)⟩, ⟨246, true, (78211/250000)⟩, ⟨457, true, (398/3125)⟩, ⟨169, true, (15267/125000)⟩, ⟨156, true, (66399/250000)⟩, ⟨479, true, (3061/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [14, 49, 26, 59, 58, 4, 21], ⟨157, true, (27911/125000)⟩⟩, ⟨.polynomial 49, [16, 64, 5], ⟨45, true, (408441/1000000)⟩⟩, ⟨.polynomial 50, [66, 24, 8], ⟨15, true, (464251/1000000)⟩⟩, ⟨.polynomial 26, [14, 65, 5], ⟨16, false, (32891/125000)⟩⟩, ⟨.polynomial 26, [26, 66, 6], ⟨17, true, (62887/200000)⟩⟩, ⟨.polynomial 51, [67, 66, 6], ⟨79, true, (301461/1000000)⟩⟩, ⟨.polynomial 29, [64, 63, 11], ⟨129, true, (38517/125000)⟩⟩, ⟨.polynomial 43, [11, 58, 56], ⟨456, true, (3917/12500)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (3917/12500)⟩, ⟨129, true, (38517/125000)⟩, ⟨79, true, (301461/1000000)⟩, ⟨17, true, (62887/200000)⟩, ⟨16, false, (32891/125000)⟩, ⟨15, true, (464251/1000000)⟩, ⟨45, true, (408441/1000000)⟩, ⟨157, true, (27911/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨456, true, (3917/12500)⟩, ⟨129, true, (38517/125000)⟩, ⟨79, true, (301461/1000000)⟩, ⟨17, true, (62887/200000)⟩, ⟨16, false, (32891/125000)⟩, ⟨15, true, (464251/1000000)⟩, ⟨45, true, (408441/1000000)⟩, ⟨157, true, (27911/125000)⟩, ⟨46, true, (179317/1000000)⟩, ⟨167, true, (5789/50000)⟩, ⟨246, true, (78211/250000)⟩, ⟨457, true, (398/3125)⟩, ⟨59, true, (20167/50000)⟩, ⟨17, false, (117977/250000)⟩, ⟨125, true, (357811/500000)⟩, ⟨47, true, (188081/1000000)⟩, ⟨146, false, (86363/200000)⟩, ⟨16, true, (21131/200000)⟩, ⟨123, true, (89549/250000)⟩, ⟨25, true, (167077/500000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 17, 19, 21, 23, 26, 30, 49, 50, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [25, 24, 9], ⟨146, true, (15089/50000)⟩⟩, ⟨.polynomial 31, [1, 17], ⟨145, true, (5659/31250)⟩⟩, ⟨.polynomial 52, [7], ⟨13, true, (464251/1000000)⟩⟩, ⟨.polynomial 53, [1], ⟨134, false, (25591/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [25, 3, 21, 12, 16, 30, 27], ⟨569, true, (217377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [26, 30, 8, 20, 17, 31, 28], ⟨579, true, (131329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [26, 5, 37, 16, 45, 43], ⟨16, true, (13207/125000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (13207/125000)⟩, ⟨579, true, (131329/1000000)⟩, ⟨569, true, (217377/1000000)⟩, ⟨134, false, (25591/31250)⟩, ⟨13, true, (464251/1000000)⟩, ⟨145, true, (5659/31250)⟩, ⟨146, true, (15089/50000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-464251/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-20167/50000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-464251/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-89549/250000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-357811/500000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-38517/125000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((25591/31250),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((25591/31250),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((8583/12500),[]), (1,[3, 6])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-217377/1000000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-13207/125000),[])]
def factor15 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((32891/125000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((2727/3125),[]), (1,[3, 8])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-131329/1000000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-62887/200000),[])]
def factor20 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((117977/250000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-27911/125000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-15089/50000),[])]
def factor28 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-301461/1000000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,5,6) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[4, 7]), (-1,[6]), (1,[0, 6]), ((-449/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (2436721/1562500)
end CoordinateRelation38
def factor38 : Polynomial := [((220/251),[2, 11]), ((267866971/392187500),[0, 2]), ((-267866971/392187500),[0, 10]), ((-2436721/1562500),[4, 11]), ((2436721/1562500),[10]), ((-2436721/1562500),[2])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-167077/500000),[])]
def factor41 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor42 : Polynomial := [((591559/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor43 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (464251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((464251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨59, true, (20167/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((20167/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (464251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((464251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (89549/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((89549/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (357811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((357811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (38517/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((38517/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (25591/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((25591/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (5659/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((5659/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨456, true, (3917/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((3917/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (217377/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((217377/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (13207/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((13207/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (32891/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((32891/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (398/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((398/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (131329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((131329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (62887/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((62887/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (117977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((117977/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (27911/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((27911/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (15089/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((15089/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (301461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((301461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (639/1000) (2436721/1562500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (639/1000) (408441/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (408441/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (167077/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((167077/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (408441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((408441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((70359/500000),(28921/200000)), ((265581/1000000),(33911/100000)), ((78209/100000),(416621/500000)), ((73283/125000),(28687/40000)), ((197021/250000),(848713/1000000)), ((417359/500000),(167721/200000)), ((170631/1000000),(148123/500000)), ((400241/1000000),(16433/31250)), ((456687/1000000),(331697/500000)), ((486177/1000000),(706117/1000000)), ((960223/1000000),1), ((159483/1000000),(145197/500000)), ((151001/500000),(33911/100000)), ((122543/125000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((19267/31250),(220/251)), ((23343/55000),(220/251)), ((1824/3125),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(173413/500000)⟩, ⟨0,2,true,(19267/31250)⟩, ⟨0,5,true,(326587/500000)⟩, ⟨1,0,false,(144657/500000)⟩, ⟨1,13,true,(85467/100000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨3,4,true,(1824/3125)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(18713/40000)), ((19267/31250),(220/251)), ((23343/55000),(40969/50000)), ((375269/500000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((19417/25000),1), ((31/251),(31657/55000)), ((272487/1000000),(1301/3125)), ((85467/100000),1)]
def cutGroup1 : List Cut := [⟨3,12,false,(1301/3125)⟩, ⟨4,4,true,(19267/31250)⟩, ⟨5,1,false,(18713/40000)⟩, ⟨6,4,true,(375269/500000)⟩, ⟨7,12,true,(272487/1000000)⟩, ⟨8,10,true,(19417/25000)⟩, ⟨9,3,false,(204947/250000)⟩, ⟨10,3,false,(40969/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(18713/40000)), ((19267/31250),(220/251)), ((23343/55000),(738231/1000000)), ((78209/100000),(220/251)), ((163501/200000),(846029/1000000)), ((18279/125000),(414369/1000000)), ((88279/250000),(640109/1000000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((19417/25000),1), ((31/251),(31657/55000)), ((272487/1000000),(91723/250000)), ((122543/125000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(78209/100000)⟩, ⟨11,5,false,(846029/1000000)⟩, ⟨11,12,false,(91723/250000)⟩, ⟨11,13,true,(122543/125000)⟩, ⟨12,3,false,(738231/1000000)⟩, ⟨13,7,false,(640109/1000000)⟩, ⟨14,6,true,(18279/125000)⟩, ⟨15,6,false,(414369/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(18713/40000)), ((19267/31250),(220/251)), ((23343/55000),(738231/1000000)), ((78209/100000),(220/251)), ((163501/200000),(846029/1000000)), ((18279/125000),(200369/500000)), ((88279/250000),(74847/125000)), ((43519/100000),(743151/1000000)), ((486177/1000000),(28873/40000)), ((19417/25000),1), ((31/251),(31657/55000)), ((272487/1000000),(91723/250000)), ((122543/125000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(200369/500000)⟩, ⟨16,7,false,(74847/125000)⟩, ⟨17,8,false,(768793/1000000)⟩, ⟨18,9,false,(782571/1000000)⟩, ⟨19,8,true,(43519/100000)⟩, ⟨20,8,false,(743151/1000000)⟩, ⟨21,9,false,(28873/40000)⟩, ⟨22,9,true,(486177/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((31/251),(18713/40000)), ((19267/31250),(220/251)), ((23343/55000),(738231/1000000)), ((78209/100000),(220/251)), ((163501/200000),(846029/1000000)), ((170631/1000000),(148123/500000)), ((400241/1000000),(16433/31250)), ((456687/1000000),(331697/500000)), ((486177/1000000),(706117/1000000)), ((19417/25000),1), ((31/251),(31657/55000)), ((272487/1000000),(91723/250000)), ((122543/125000),1)]
def cutGroup4 : List Cut := [⟨23,9,false,(706117/1000000)⟩, ⟨24,6,true,(170631/1000000)⟩, ⟨25,8,false,(331697/500000)⟩, ⟨26,6,false,(21199/62500)⟩, ⟨27,7,false,(16433/31250)⟩, ⟨28,6,false,(148123/500000)⟩, ⟨28,7,true,(400241/1000000)⟩, ⟨29,8,true,(456687/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((78209/100000),(848713/1000000)), ((550287/1000000),(738231/1000000)), ((78209/100000),(848713/1000000)), ((163501/200000),(167721/200000)), ((170631/1000000),(148123/500000)), ((400241/1000000),(16433/31250)), ((456687/1000000),(331697/500000)), ((486177/1000000),(706117/1000000)), ((19417/25000),1), ((31/251),(6229/20000)), ((272487/1000000),(33911/100000)), ((122543/125000),1)]
def cutGroup5 : List Cut := [⟨30,2,true,(78209/100000)⟩, ⟨31,1,false,(91723/250000)⟩, ⟨32,2,false,(848713/1000000)⟩, ⟨32,3,true,(550287/1000000)⟩, ⟨32,11,false,(6229/20000)⟩, ⟨33,4,false,(848713/1000000)⟩, ⟨34,5,false,(167721/200000)⟩, ⟨34,12,false,(33911/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((70359/500000),(36499/200000)), ((265581/1000000),(33911/100000)), ((78209/100000),(848713/1000000)), ((550287/1000000),(738231/1000000)), ((78209/100000),(848713/1000000)), ((163501/200000),(167721/200000)), ((170631/1000000),(148123/500000)), ((400241/1000000),(16433/31250)), ((456687/1000000),(331697/500000)), ((486177/1000000),(706117/1000000)), ((826813/1000000),1), ((31/251),(6229/20000)), ((272487/1000000),(33911/100000)), ((122543/125000),1)]
def cutGroup6 : List Cut := [⟨35,1,true,(130051/1000000)⟩, ⟨36,1,true,(17371/100000)⟩, ⟨37,1,true,(187817/1000000)⟩, ⟨38,10,true,(826813/1000000)⟩, ⟨39,0,true,(70359/500000)⟩, ⟨39,1,false,(33911/100000)⟩, ⟨40,1,true,(109643/500000)⟩, ⟨41,1,true,(265581/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((70359/500000),(28921/200000)), ((265581/1000000),(33911/100000)), ((78209/100000),(416621/500000)), ((73283/125000),(28687/40000)), ((197021/250000),(848713/1000000)), ((417359/500000),(167721/200000)), ((170631/1000000),(148123/500000)), ((400241/1000000),(16433/31250)), ((456687/1000000),(331697/500000)), ((486177/1000000),(706117/1000000)), ((826813/1000000),1), ((159483/1000000),(6229/20000)), ((151001/500000),(33911/100000)), ((122543/125000),1)]
def cutGroup7 : List Cut := [⟨42,3,false,(28687/40000)⟩, ⟨2,0,false,(28921/200000)⟩, ⟨2,5,true,(417359/500000)⟩, ⟨43,11,true,(159483/1000000)⟩, ⟨6,4,true,(197021/250000)⟩, ⟨7,12,true,(151001/500000)⟩, ⟨8,2,false,(416621/500000)⟩, ⟨8,3,true,(73283/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨8,10,true,(960223/1000000)⟩, ⟨8,11,false,(145197/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor11.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor11 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact coordinate_false p hbox hs hstate48


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpppmm
