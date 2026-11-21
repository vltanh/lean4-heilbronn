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

/-! The scalar contradiction of the HA/EF route Rpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpppmp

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (5,2,6) false, Bracket.fact (9,2,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb19 := (Bracket.fact (0,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,2,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,2,6) false
    exact h
  let tb22 := (Bracket.fact (5,2,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,7,9⟩) ht22
      (by decide : Plucker.infer ⟨0,2,5,7,9⟩ tb22 = some (Bracket.fact (0,7,9) true))
  let tb23 := (Bracket.fact (0,7,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨146, false, (32841971/62750000)⟩, ⟨459, false, (1287791061/2761000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (1287791061/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1287791061/2761000000))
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,9)]), (-1,[(5,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (-1,[256, 129]), (1,[259, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(1,[14, 479]), (-1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(1,[125, 569]), (-1,[256, 159]), (-1,[259, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(1,[256, 579]), (-1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(1,[46, 167]), (-1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,0,4,7,9⟩
def clause : Clause := [[(1,[46, 679]), (-1,[67, 469]), (-1,[69, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [[(-1,[256, 169]), (1,[126, 569]), (-1,[269, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,4,5,7,9⟩
def clause : Clause := [[(1,[456, 679]), (-1,[467, 569]), (-1,[469, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(1,[27, 579]), (-1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(1,[457, 679]), (-1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(1,[157, 679]), (-1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨9,2,4,5,6⟩
def clause : Clause := [[(1,[249, 569]), (-1,[259, 469]), (-1,[269, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨9,2,5,6,8⟩
def clause : Clause := [[(-1,[259, 689]), (-1,[269, 589]), (1,[289, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (-1,[146, 29]), (1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 6 2 5 1 9
def clause : Clause := [[(1,[125, 469]), (-1,[159, 246]), (-1,[129, 456]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 2 5 1 6
def clause : Clause := [[(-1,[125, 467]), (1,[156, 247]), (-1,[126, 457]), (-1,[256, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 7 2 5 6 9
def clause : Clause := [[(-1,[256, 479]), (1,[569, 247]), (-1,[269, 457]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (5,4,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(1,[25, 579]), (-1,[57, 259]), (-1,[59, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (-1,[126, 567]), (1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(1,[456, 167]), (-1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (-1,[146, 569]), (1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(1,[47, 167]), (-1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(1,[17, 679]), (-1,[67, 179]), (-1,[79, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨9,5,1,6,7⟩
def clause : Clause := [[(-1,[159, 679]), (1,[569, 179]), (-1,[579, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 2 4 6 7
def clause : Clause := [[(-1,[246, 57]), (-1,[467, 25]), (1,[267, 45]), (-1,[247, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 5 2 4 6 9
def clause : Clause := [[(1,[246, 59]), (-1,[469, 25]), (-1,[269, 45]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (1,[679, 15]), (-1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 7 2 4 1 6
def clause : Clause := [[(-1,[124, 67]), (-1,[146, 27]), (-1,[126, 47]), (1,[246, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 5 0 4 6 7
def clause : Clause := [[(-1,[46, 257]), (-1,[467, 25]), (-1,[67, 245]), (1,[47, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(-1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (1,[17, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 1 4 5 6 7
def clause : Clause := [[(1,[456, 127]), (-1,[567, 124]), (-1,[467, 125]), (-1,[457, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(1,[156, 279]), (-1,[167, 259]), (-1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 6 0 2 5 7
def clause : Clause := [[(-1,[25, 467]), (-1,[257, 46]), (-1,[57, 246]), (1,[27, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [[(-1,[124, 567]), (-1,[146, 257]), (-1,[126, 457]), (1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 5 7 2 4 6 9
def clause : Clause := [[(1,[246, 579]), (-1,[469, 257]), (-1,[269, 457]), (-1,[249, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 9 2 1 6 7
def clause : Clause := [[(-1,[126, 579]), (-1,[167, 259]), (-1,[267, 159]), (1,[127, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 6 4 5 7 9
def clause : Clause := [[(-1,[457, 169]), (-1,[579, 146]), (1,[479, 156]), (1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 1 7 2 5 6 9
def clause : Clause := [[(-1,[256, 179]), (1,[569, 127]), (-1,[269, 157]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 1 9 0 2 5 7
def clause : Clause := [[(1,[25, 179]), (-1,[257, 19]), (-1,[57, 129]), (-1,[27, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 7 2 4 5 9
def clause : Clause := [[(1,[245, 679]), (1,[459, 267]), (-1,[259, 467]), (-1,[249, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (1,[125, 69]), (-1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (-1,[257, 69]), (-1,[57, 269]), (1,[27, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 5) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 19], ⟨679, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [16, 56, 27], ⟨46, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [12, 42, 28], ⟨246, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [10, 46, 41], ⟨569, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [11, 46, 41], ⟨579, false, (380989/1000000)⟩⟩, ⟨.polynomial 5, [65, 60, 64, 62, 19], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [70, 45, 69, 47, 14], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 7, [57, 53, 56, 54, 13], ⟨234, true, (107811/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (107811/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨46, true, (68553/500000)⟩, ⟨579, false, (380989/1000000)⟩, ⟨569, false, (380989/1000000)⟩, ⟨246, false, (100899/200000)⟩, ⟨46, false, (380989/1000000)⟩, ⟨679, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 46, 53, 51, 15], ⟨246, true, (276987/1000000)⟩⟩, ⟨.polynomial 8, [6, 16, 57, 47, 54], ⟨256, false, (105169/200000)⟩⟩, ⟨.polynomial 9, [54, 48, 53, 49, 17], ⟨126, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [73, 39, 71, 45, 15], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 11, [0, 39, 70, 40, 28], ⟨489, true, (54257/500000)⟩⟩, ⟨.polynomial 12, [72, 36, 7, 38, 13], ⟨47, true, (923/6250)⟩⟩, ⟨.polynomial 13, [0, 38, 72, 39, 29], ⟨479, true, (51977/500000)⟩⟩, ⟨.polynomial 14, [58, 35, 56, 36, 23], ⟨569, true, (107811/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (107811/1000000)⟩, ⟨479, true, (51977/500000)⟩, ⟨47, true, (923/6250)⟩, ⟨489, true, (54257/500000)⟩, ⟨48, true, (1736/15625)⟩, ⟨126, true, (120173/1000000)⟩, ⟨256, false, (105169/200000)⟩, ⟨246, true, (276987/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [24, 12, 59, 36, 57], ⟨156, false, (52923/125000)⟩⟩, ⟨.polynomial 15, [59, 1, 58, 36, 7], ⟨579, true, (70903/500000)⟩⟩, ⟨.polynomial 16, [81, 44, 77, 7, 28], ⟨16, true, (24951/200000)⟩⟩, ⟨.polynomial 17, [78, 39, 73, 49, 33], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 18, [64, 52, 9, 53, 3], ⟨123, true, (4731/15625)⟩⟩, ⟨.polynomial 19, [65, 47, 10, 51, 31], ⟨156, true, (237843/1000000)⟩⟩, ⟨.polynomial 20, [55, 40, 54, 42, 5], ⟨139, true, (5471/40000)⟩⟩, ⟨.polynomial 21, [4, 46, 76, 49, 21], ⟨167, true, (98557/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (98557/1000000)⟩, ⟨139, true, (5471/40000)⟩, ⟨156, true, (237843/1000000)⟩, ⟨123, true, (4731/15625)⟩, ⟨149, true, (23039/200000)⟩, ⟨16, true, (24951/200000)⟩, ⟨579, true, (70903/500000)⟩, ⟨156, false, (52923/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [77, 46, 76, 47, 23], ⟨46, true, (28239/125000)⟩⟩, ⟨.polynomial 23, [68, 47, 63, 54, 22], ⟨569, true, (102863/500000)⟩⟩, ⟨.polynomial 24, [69, 44, 64, 4, 22], ⟨126, true, (63081/500000)⟩⟩, ⟨.polynomial 25, [50, 1, 49, 46, 26], ⟨456, true, (294369/1000000)⟩⟩, ⟨.polynomial 26, [84, 65, 79, 70, 23], ⟨27, true, (8513/62500)⟩⟩, ⟨.polynomial 27, [82, 14, 80, 52, 28], ⟨47, true, (58141/250000)⟩⟩, ⟨.polynomial 28, [53, 12, 15, 49, 29], ⟨457, true, (149247/1000000)⟩⟩, ⟨.polynomial 29, [50, 48, 13, 7, 30], ⟨157, true, (147741/1000000)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (147741/1000000)⟩, ⟨457, true, (149247/1000000)⟩, ⟨47, true, (58141/250000)⟩, ⟨27, true, (8513/62500)⟩, ⟨456, true, (294369/1000000)⟩, ⟨126, true, (63081/500000)⟩, ⟨569, true, (102863/500000)⟩, ⟨46, true, (28239/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [25, 54, 90, 70, 41], ⟨69, true, (53977/500000)⟩⟩, ⟨.polynomial 31, [26, 53, 87, 74, 46], ⟨129, true, (14123/125000)⟩⟩, ⟨.polynomial 32, [43, 30, 72, 61, 75], ⟨469, false, (58589/125000)⟩⟩, ⟨.polynomial 33, [76, 22, 71, 62, 44], ⟨589, true, (115523/1000000)⟩⟩, ⟨.polynomial 34, [41, 32, 74, 0, 77], ⟨689, false, (232847/500000)⟩⟩, ⟨.polynomial 35, [69, 95, 55, 99, 14, 12, 52], ⟨369, true, (161689/1000000)⟩⟩, ⟨.polynomial 36, [17, 95, 70, 102, 11, 99, 52], ⟨236, true, (18323/100000)⟩⟩, ⟨.polynomial 37, [98, 77, 65, 32, 14, 5, 48], ⟨16, true, (5483/40000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (5483/40000)⟩, ⟨236, true, (18323/100000)⟩, ⟨369, true, (161689/1000000)⟩, ⟨689, false, (232847/500000)⟩, ⟨589, true, (115523/1000000)⟩, ⟨469, false, (58589/125000)⟩, ⟨129, true, (14123/125000)⟩, ⟨69, true, (53977/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (5483/40000)⟩, ⟨236, true, (18323/100000)⟩, ⟨369, true, (161689/1000000)⟩, ⟨689, false, (232847/500000)⟩, ⟨469, false, (58589/125000)⟩, ⟨129, true, (14123/125000)⟩, ⟨69, true, (53977/500000)⟩, ⟨157, true, (147741/1000000)⟩, ⟨457, true, (149247/1000000)⟩, ⟨47, true, (58141/250000)⟩, ⟨27, true, (8513/62500)⟩, ⟨456, true, (294369/1000000)⟩, ⟨126, true, (63081/500000)⟩, ⟨46, true, (28239/125000)⟩, ⟨167, true, (98557/1000000)⟩, ⟨139, true, (5471/40000)⟩, ⟨149, true, (23039/200000)⟩, ⟨156, false, (52923/125000)⟩, ⟨246, true, (276987/1000000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨569, false, (380989/1000000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨459, false, (1287791061/2761000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 23, 31, 32, 33, 36, 39, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 63, 65, 66, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 83, 84, 86, 87, 89, 91, 93, 94, 96, 97, 99, 102, 103, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [41, 48, 40, 49, 11, 5, 28], ⟨156, true, (271959/1000000)⟩⟩, ⟨.polynomial 39, [58, 16, 57, 44, 7, 43, 23], ⟨13, true, (39757/125000)⟩⟩, ⟨.polynomial 40, [53, 17, 50, 46, 51, 45, 23], ⟨123, true, (19943/50000)⟩⟩, ⟨.polynomial 41, [54, 19, 51, 44, 52, 43, 32], ⟨569, true, (135341/500000)⟩⟩, ⟨.polynomial 42, [41, 22, 9, 15, 53, 44, 31], ⟨469, true, (301007/1000000)⟩⟩, ⟨.polynomial 43, [57, 43, 17, 13, 56, 44, 22], ⟨247, true, (258201/1000000)⟩⟩, ⟨.polynomial 44, [43, 0, 11, 14, 55, 45, 33], ⟨479, true, (31399/250000)⟩⟩, ⟨.polynomial 45, [58, 0, 55, 15, 56, 45, 28], ⟨247, true, (74453/250000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (74453/250000)⟩, ⟨479, true, (31399/250000)⟩, ⟨247, true, (258201/1000000)⟩, ⟨469, true, (301007/1000000)⟩, ⟨569, true, (135341/500000)⟩, ⟨123, true, (19943/50000)⟩, ⟨13, true, (39757/125000)⟩, ⟨156, true, (271959/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [27, 15, 54, 58, 5, 16, 37], ⟨357, true, (16621/125000)⟩⟩, ⟨.polynomial 47, [73, 23, 63, 66, 72, 47, 43], ⟨267, true, (11823/100000)⟩⟩, ⟨.polynomial 48, [72, 24, 56, 67, 8, 48, 44], ⟨367, true, (130877/1000000)⟩⟩, ⟨.polynomial 49, [48, 1, 16, 47, 60, 25, 38], ⟨679, true, (107111/1000000)⟩⟩, ⟨.polynomial 49, [39, 34, 49, 2, 17, 48, 61], ⟨167, false, (9639/62500)⟩⟩, ⟨.polynomial 50, [77, 48, 74, 61, 76, 8, 42], ⟨69, true, (61311/500000)⟩⟩, ⟨.polynomial 51, [59, 62, 67, 16, 69, 9, 17], ⟨234, true, (110973/1000000)⟩⟩, ⟨.polynomial 52, [25, 74, 65], ⟨25, true, (10069/31250)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (10069/31250)⟩, ⟨234, true, (110973/1000000)⟩, ⟨69, true, (61311/500000)⟩, ⟨167, false, (9639/62500)⟩, ⟨679, true, (107111/1000000)⟩, ⟨367, true, (130877/1000000)⟩, ⟨267, true, (11823/100000)⟩, ⟨357, true, (16621/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [50, 29, 16], ⟨146, false, (195001/500000)⟩⟩, ⟨.polynomial 54, [51, 26, 56], ⟨17, false, (17097/40000)⟩⟩, ⟨.polynomial 55, [0, 75, 32], ⟨16, false, (58967/250000)⟩⟩, ⟨.polynomial 55, [19, 76, 33], ⟨17, true, (41079/125000)⟩⟩, ⟨.polynomial 56, [21, 32, 63], ⟨123, true, (50299/125000)⟩⟩, ⟨.polynomial 57, [49, 70, 44], ⟨245, false, (162229/250000)⟩⟩, ⟨.polynomial 58, [51, 14, 61], ⟨127, false, (485683/1000000)⟩⟩, ⟨.polynomial 59, [15, 70, 16], ⟨249, true, (87801/125000)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (87801/125000)⟩, ⟨127, false, (485683/1000000)⟩, ⟨245, false, (162229/250000)⟩, ⟨123, true, (50299/125000)⟩, ⟨17, true, (41079/125000)⟩, ⟨16, false, (58967/250000)⟩, ⟨17, false, (17097/40000)⟩, ⟨146, false, (195001/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [74, 14, 60], ⟨256, true, (30423/100000)⟩⟩, ⟨.polynomial 61, [51, 73, 21], ⟨256, false, (389307/1000000)⟩⟩, ⟨.polynomial 61, [1, 52, 74], ⟨569, false, (355759/1000000)⟩⟩, ⟨.polynomial 62, [17, 75, 15], ⟨279, true, (318341/1000000)⟩⟩, ⟨.polynomial 63, [36, 66, 64], ⟨456, true, (335247/1000000)⟩⟩, ⟨.polynomial 64, [0, 33, 25], ⟨459, true, (137217/1000000)⟩⟩, ⟨.polynomial 65, [69, 68, 44], ⟨146, true, (284557/1000000)⟩⟩, ⟨.polynomial 66, [69, 24, 19], ⟨469, true, (325707/1000000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (325707/1000000)⟩, ⟨146, true, (284557/1000000)⟩, ⟨459, true, (137217/1000000)⟩, ⟨456, true, (335247/1000000)⟩, ⟨279, true, (318341/1000000)⟩, ⟨569, false, (355759/1000000)⟩, ⟨256, false, (389307/1000000)⟩, ⟨256, true, (30423/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 67, [3, 6], ⟨245, true, (207667/1000000)⟩⟩, ⟨.polynomial 68, [4, 16], ⟨145, true, (207439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,4, true⟩, [68, 73, 14, 43, 68], ⟨47, false, (331357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [69, 74, 15, 44, 100, 20, 14], ⟨237, true, (196401/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [18, 50, 93, 36, 101, 15, 0], ⟨236, true, (96739/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,4, false⟩, [19, 51, 94, 37, 101, 91, 29], ⟨246, true, (160347/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,1, false⟩, [20, 52, 95, 38, 101, 15], ⟨126, false, (246573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [69, 41, 87, 2, 70, 64], ⟨356, false, (659989/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, false, (659989/1000000)⟩, ⟨126, false, (246573/1000000)⟩, ⟨246, true, (160347/500000)⟩, ⟨236, true, (96739/500000)⟩, ⟨237, true, (196401/1000000)⟩, ⟨47, false, (331357/1000000)⟩, ⟨145, true, (207439/1000000)⟩, ⟨245, true, (207667/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, false, (659989/1000000)⟩, ⟨126, false, (246573/1000000)⟩, ⟨246, true, (160347/500000)⟩, ⟨47, false, (331357/1000000)⟩, ⟨145, true, (207439/1000000)⟩, ⟨245, true, (207667/1000000)⟩, ⟨469, true, (325707/1000000)⟩, ⟨146, true, (284557/1000000)⟩, ⟨459, true, (137217/1000000)⟩, ⟨456, true, (335247/1000000)⟩, ⟨279, true, (318341/1000000)⟩, ⟨569, false, (355759/1000000)⟩, ⟨256, true, (30423/100000)⟩, ⟨249, true, (87801/125000)⟩, ⟨245, false, (162229/250000)⟩, ⟨16, false, (58967/250000)⟩, ⟨25, true, (10069/31250)⟩, ⟨69, true, (61311/500000)⟩, ⟨167, false, (9639/62500)⟩, ⟨367, true, (130877/1000000)⟩, ⟨267, true, (11823/100000)⟩, ⟨357, true, (16621/125000)⟩, ⟨247, true, (74453/250000)⟩, ⟨479, true, (31399/250000)⟩, ⟨156, true, (271959/1000000)⟩, ⟨129, true, (14123/125000)⟩, ⟨457, true, (149247/1000000)⟩, ⟨126, true, (63081/500000)⟩, ⟨46, true, (28239/125000)⟩, ⟨139, true, (5471/40000)⟩, ⟨149, true, (23039/200000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨459, false, (1287791061/2761000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 24, 26, 27, 29, 30, 31, 32, 33, 39, 45, 48, 52, 53, 55, 56, 60, 62, 63, 64, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 92, 97, 98, 99, 100, 101, 103] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 7, 27, 2, 48, 8, 44], ⟨569, true, (294481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 7, 48, 3, 57, 56, 53], ⟨16, true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [39, 8, 49, 4, 39], ⟨246, false, (114447/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, true⟩, [40, 9, 50, 5, 8, 38], ⟨256, false, (371247/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [0, 47, 24, 53, 52, 3], ⟨579, true, (247621/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,5, true⟩, [40, 4, 52, 17, 40], ⟨256, false, (91377/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [41, 5, 53, 18, 56, 31], ⟨126, true, (131363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [42, 6, 54, 19, 21, 40], ⟨456, false, (495037/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, false, (495037/1000000)⟩, ⟨126, true, (131363/1000000)⟩, ⟨256, false, (91377/250000)⟩, ⟨579, true, (247621/1000000)⟩, ⟨256, false, (371247/1000000)⟩, ⟨246, false, (114447/250000)⟩, ⟨16, true, (4899/31250)⟩, ⟨569, true, (294481/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [43, 7, 55, 20, 46, 12, 38], ⟨146, false, (85487/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [44, 8, 56, 21, 46, 17], ⟨469, false, (397163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [45, 9, 57, 22, 46, 54], ⟨156, false, (358977/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,2, false⟩, [46, 6, 21, 60, 27, 42], ⟨27, true, (29907/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 55, 31, 33, 41, 56, 54], ⟨179, true, (3099/31250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,9, true⟩, [5, 56, 58, 39, 26, 61, 60], ⟨279, true, (40049/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [6, 57, 59, 40, 21, 38], ⟨167, true, (104549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [7, 58, 60, 41, 21, 14], ⟨679, true, (116511/1000000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (116511/1000000)⟩, ⟨167, true, (104549/1000000)⟩, ⟨279, true, (40049/125000)⟩, ⟨179, true, (3099/31250)⟩, ⟨27, true, (29907/200000)⟩, ⟨156, false, (358977/1000000)⟩, ⟨469, false, (397163/1000000)⟩, ⟨146, false, (85487/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [7, 1, 61, 62, 71, 44], ⟨47, true, (250189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [8, 2, 62, 63, 58, 32], ⟨17, false, (101889/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 3, 63, 64, 56, 19], ⟨127, false, (466793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [10, 4, 64, 65, 16, 12], ⟨267, false, (173051/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,1, true⟩, [10, 4, 43, 65, 11, 50], ⟨147, false, (13459/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [11, 5, 44, 66, 11], ⟨479, false, (46913/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,1, true⟩, [12, 6, 45, 67, 56, 11, 66], ⟨157, false, (68541/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [13, 7, 46, 68, 56, 34], ⟨579, false, (322209/1000000)⟩⟩]
def state12 : List Endpoint := [⟨579, false, (322209/1000000)⟩, ⟨157, false, (68541/200000)⟩, ⟨479, false, (46913/250000)⟩, ⟨147, false, (13459/100000)⟩, ⟨267, false, (173051/1000000)⟩, ⟨127, false, (466793/1000000)⟩, ⟨17, false, (101889/250000)⟩, ⟨47, true, (250189/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 1,6, false⟩, [14, 8, 47, 69, 31, 66], ⟨167, true, (52627/500000)⟩⟩, ⟨.polynomial 0, [68, 9], ⟨259, true, (716361/1000000)⟩⟩, ⟨.polynomial 69, [14, 79, 75], ⟨25, true, (67107/200000)⟩⟩, ⟨.polynomial 70, [10, 80, 53], ⟨45, true, (123109/250000)⟩⟩, ⟨.polynomial 1, [69, 26, 35], ⟨46, false, (19479/62500)⟩⟩, ⟨.polynomial 71, [83, 46, 28], ⟨59, true, (510103/1000000)⟩⟩, ⟨.polynomial 72, [28, 81, 5], ⟨17, true, (177511/500000)⟩⟩, ⟨.polynomial 73, [82, 48, 15], ⟨79, true, (332133/1000000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (332133/1000000)⟩, ⟨17, true, (177511/500000)⟩, ⟨59, true, (510103/1000000)⟩, ⟨46, false, (19479/62500)⟩, ⟨45, true, (123109/250000)⟩, ⟨25, true, (67107/200000)⟩, ⟨259, true, (716361/1000000)⟩, ⟨167, true, (52627/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨79, true, (332133/1000000)⟩, ⟨17, true, (177511/500000)⟩, ⟨59, true, (510103/1000000)⟩, ⟨46, false, (19479/62500)⟩, ⟨45, true, (123109/250000)⟩, ⟨25, true, (67107/200000)⟩, ⟨259, true, (716361/1000000)⟩, ⟨167, true, (52627/500000)⟩, ⟨579, false, (322209/1000000)⟩, ⟨157, false, (68541/200000)⟩, ⟨479, false, (46913/250000)⟩, ⟨147, false, (13459/100000)⟩, ⟨267, false, (173051/1000000)⟩, ⟨127, false, (466793/1000000)⟩, ⟨17, false, (101889/250000)⟩, ⟨679, true, (116511/1000000)⟩, ⟨279, true, (40049/125000)⟩, ⟨179, true, (3099/31250)⟩, ⟨156, false, (358977/1000000)⟩, ⟨126, true, (131363/1000000)⟩, ⟨256, false, (91377/250000)⟩, ⟨246, false, (114447/250000)⟩, ⟨16, true, (4899/31250)⟩, ⟨569, true, (294481/1000000)⟩, ⟨246, true, (160347/500000)⟩, ⟨47, false, (331357/1000000)⟩, ⟨145, true, (207439/1000000)⟩, ⟨146, true, (284557/1000000)⟩, ⟨456, true, (335247/1000000)⟩, ⟨569, false, (355759/1000000)⟩, ⟨256, true, (30423/100000)⟩, ⟨69, true, (61311/500000)⟩, ⟨167, false, (9639/62500)⟩, ⟨267, true, (11823/100000)⟩, ⟨247, true, (74453/250000)⟩, ⟨479, true, (31399/250000)⟩, ⟨156, true, (271959/1000000)⟩, ⟨129, true, (14123/125000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 25, 26, 29, 30, 31, 34, 35, 36, 39, 41, 43, 44, 49, 50, 52, 54, 55, 56, 57, 64, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 2, [24, 19, 27], ⟨124, true, (368307/500000)⟩⟩, ⟨.polynomial 74, [35, 17, 36], ⟨249, true, (3719/5000)⟩⟩, ⟨.polynomial 74, [43, 18, 37], ⟨247, false, (430507/1000000)⟩⟩, ⟨.polynomial 75, [33, 22, 39], ⟨125, true, (22111/31250)⟩⟩, ⟨.polynomial 76, [23, 37, 11], ⟨127, true, (354847/1000000)⟩⟩, ⟨.polynomial 77, [38, 54, 20], ⟨279, true, (327741/1000000)⟩⟩, ⟨.polynomial 78, [54, 53, 13], ⟨146, true, (145627/500000)⟩⟩, ⟨.polynomial 79, [54, 42, 22], ⟨469, true, (335107/1000000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (335107/1000000)⟩, ⟨146, true, (145627/500000)⟩, ⟨279, true, (327741/1000000)⟩, ⟨127, true, (354847/1000000)⟩, ⟨125, true, (22111/31250)⟩, ⟨247, false, (430507/1000000)⟩, ⟨249, true, (3719/5000)⟩, ⟨124, true, (368307/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [13, 45, 64, 14, 48], ⟨29, true, (124541/1000000)⟩⟩, ⟨.polynomial 9, [5, 58, 39, 46, 48], ⟨126, true, (133037/1000000)⟩⟩, ⟨.polynomial 80, [63, 16, 12, 60, 18], ⟨25, true, (353997/1000000)⟩⟩, ⟨.polynomial 15, [61, 34, 17, 56, 31], ⟨579, true, (257199/1000000)⟩⟩, ⟨.polynomial 81, [38, 56, 5, 58, 30], ⟨149, true, (32299/250000)⟩⟩, ⟨.polynomial 21, [35, 60, 64, 6, 16], ⟨167, true, (16711/125000)⟩⟩, ⟨.polynomial 22, [65, 6, 45, 61, 52], ⟨46, true, (138987/500000)⟩⟩, ⟨.polynomial 22, [66, 7, 46, 62, 18], ⟨679, true, (27317/200000)⟩⟩]
def state15 : List Endpoint := [⟨679, true, (27317/200000)⟩, ⟨46, true, (138987/500000)⟩, ⟨167, true, (16711/125000)⟩, ⟨149, true, (32299/250000)⟩, ⟨579, true, (257199/1000000)⟩, ⟨25, true, (353997/1000000)⟩, ⟨126, true, (133037/1000000)⟩, ⟨29, true, (124541/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [19, 54, 47, 63, 67], ⟨469, false, (195291/500000)⟩⟩, ⟨.polynomial 82, [68, 61, 48, 3, 55], ⟨16, true, (6541/40000)⟩⟩, ⟨.polynomial 83, [48, 11, 8, 46, 36], ⟨246, true, (371077/1000000)⟩⟩, ⟨.polynomial 84, [0, 64, 49, 66, 31], ⟨456, true, (362919/1000000)⟩⟩, ⟨.polynomial 23, [50, 12, 69, 0, 49], ⟨246, true, (381441/1000000)⟩⟩, ⟨.polynomial 23, [51, 13, 70, 1, 42], ⟨569, true, (296427/1000000)⟩⟩, ⟨.polynomial 85, [1, 66, 71, 15, 5], ⟨126, true, (40043/250000)⟩⟩, ⟨.polynomial 86, [53, 9, 0, 68, 41], ⟨267, true, (30959/200000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (30959/200000)⟩, ⟨126, true, (40043/250000)⟩, ⟨569, true, (296427/1000000)⟩, ⟨246, true, (381441/1000000)⟩, ⟨456, true, (362919/1000000)⟩, ⟨246, true, (371077/1000000)⟩, ⟨16, true, (6541/40000)⟩, ⟨469, false, (195291/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [54, 10, 1, 69, 36], ⟨156, true, (321107/1000000)⟩⟩, ⟨.polynomial 86, [37, 43, 2, 70, 11], ⟨256, false, (353251/1000000)⟩⟩, ⟨.polynomial 87, [2, 70, 75, 12, 64], ⟨126, true, (175193/1000000)⟩⟩, ⟨.polynomial 88, [20, 72, 74, 2, 59], ⟨456, true, (73853/200000)⟩⟩, ⟨.polynomial 89, [0, 72, 21, 6, 46], ⟨469, true, (336169/1000000)⟩⟩, ⟨.polynomial 90, [47, 67, 74, 73, 15], ⟨569, false, (21657/62500)⟩⟩, ⟨.polynomial 91, [83, 25, 31, 80, 39], ⟨27, true, (192637/1000000)⟩⟩, ⟨.polynomial 92, [32, 78, 82, 79, 63], ⟨47, true, (54033/200000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (54033/200000)⟩, ⟨27, true, (192637/1000000)⟩, ⟨569, false, (21657/62500)⟩, ⟨469, true, (336169/1000000)⟩, ⟨456, true, (73853/200000)⟩, ⟨126, true, (175193/1000000)⟩, ⟨256, false, (353251/1000000)⟩, ⟨156, true, (321107/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨47, true, (54033/200000)⟩, ⟨27, true, (192637/1000000)⟩, ⟨569, false, (21657/62500)⟩, ⟨469, true, (336169/1000000)⟩, ⟨126, true, (175193/1000000)⟩, ⟨256, false, (353251/1000000)⟩, ⟨267, true, (30959/200000)⟩, ⟨16, true, (6541/40000)⟩, ⟨469, false, (195291/500000)⟩, ⟨679, true, (27317/200000)⟩, ⟨46, true, (138987/500000)⟩, ⟨167, true, (16711/125000)⟩, ⟨149, true, (32299/250000)⟩, ⟨579, true, (257199/1000000)⟩, ⟨25, true, (353997/1000000)⟩, ⟨29, true, (124541/1000000)⟩, ⟨146, true, (145627/500000)⟩, ⟨279, true, (327741/1000000)⟩, ⟨247, false, (430507/1000000)⟩, ⟨249, true, (3719/5000)⟩, ⟨124, true, (368307/500000)⟩, ⟨79, true, (332133/1000000)⟩, ⟨45, true, (123109/250000)⟩, ⟨259, true, (716361/1000000)⟩, ⟨479, false, (46913/250000)⟩, ⟨147, false, (13459/100000)⟩, ⟨267, false, (173051/1000000)⟩, ⟨127, false, (466793/1000000)⟩, ⟨17, false, (101889/250000)⟩, ⟨179, true, (3099/31250)⟩, ⟨156, false, (358977/1000000)⟩, ⟨246, false, (114447/250000)⟩, ⟨47, false, (331357/1000000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 8, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 30, 31, 32, 36, 38, 42, 43, 44, 45, 46, 49, 50, 53, 57, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [0, 29, 21, 41, 28], ⟨479, true, (70763/500000)⟩⟩, ⟨.polynomial 27, [45, 0, 22, 41, 34], ⟨47, true, (287649/1000000)⟩⟩, ⟨.polynomial 94, [30, 35, 46, 31, 13], ⟨79, false, (99467/250000)⟩⟩, ⟨.polynomial 95, [9, 2, 20, 43, 36], ⟨247, true, (34209/100000)⟩⟩, ⟨.polynomial 28, [44, 17, 3, 42, 37], ⟨457, true, (121071/500000)⟩⟩, ⟨.polynomial 29, [43, 34, 18, 16, 38], ⟨157, true, (142377/500000)⟩⟩, ⟨.polynomial 31, [21, 45, 51, 29, 41], ⟨129, true, (29623/250000)⟩⟩, ⟨.polynomial 96, [46, 16, 20, 44, 9], ⟨179, true, (105687/1000000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (105687/1000000)⟩, ⟨129, true, (29623/250000)⟩, ⟨157, true, (142377/500000)⟩, ⟨457, true, (121071/500000)⟩, ⟨247, true, (34209/100000)⟩, ⟨79, false, (99467/250000)⟩, ⟨47, true, (287649/1000000)⟩, ⟨479, true, (70763/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [28, 55, 24, 22, 12, 30, 44], ⟨246, true, (97683/250000)⟩⟩, ⟨.polynomial 98, [0, 55, 49, 23, 5, 56, 35], ⟨45, true, (584071/1000000)⟩⟩, ⟨.polynomial 99, [13, 24, 52, 0, 29, 57, 41], ⟨59, true, (529709/1000000)⟩⟩, ⟨.polynomial 100, [22, 0, 3, 58, 48, 57, 44], ⟨15, true, (36443/62500)⟩⟩, ⟨.polynomial 101, [7, 57, 25, 60, 36, 48, 40], ⟨459, true, (9467/50000)⟩⟩, ⟨.polynomial 102, [44, 41, 29, 14, 17, 11, 57], ⟨124, false, (86101/100000)⟩⟩, ⟨.polynomial 102, [45, 42, 34, 58, 18, 12, 30], ⟨27, false, (116179/500000)⟩⟩, ⟨.polynomial 102, [35, 59, 31, 16, 19, 13, 43], ⟨246, true, (214701/500000)⟩⟩]
def state19 : List Endpoint := [⟨246, true, (214701/500000)⟩, ⟨27, false, (116179/500000)⟩, ⟨124, false, (86101/100000)⟩, ⟨459, true, (9467/50000)⟩, ⟨15, true, (36443/62500)⟩, ⟨59, true, (529709/1000000)⟩, ⟨45, true, (584071/1000000)⟩, ⟨246, true, (97683/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 102, [36, 60, 32, 17, 20, 14, 47], ⟨17, true, (76457/200000)⟩⟩, ⟨.polynomial 103, [56, 18, 10, 63, 40, 0, 14], ⟨125, true, (190257/250000)⟩⟩, ⟨.polynomial 104, [57, 16, 30, 64, 5, 1, 15], ⟨145, true, (873/3125)⟩⟩, ⟨.polynomial 105, [51, 24, 29, 62, 59, 33, 63], ⟨245, false, (125331/200000)⟩⟩, ⟨.polynomial 106, [48, 25, 27, 63, 64, 2, 31], ⟨25, false, (433743/1000000)⟩⟩, ⟨.polynomial 106, [28, 64, 32, 35, 65, 3, 49], ⟨256, true, (81773/250000)⟩⟩, ⟨.polynomial 107, [60, 42, 62, 4, 17, 26, 49], ⟨456, true, (48657/125000)⟩⟩, ⟨.polynomial 38, [4, 65, 39, 46, 0, 16, 53], ⟨249, true, (31283/40000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (31283/40000)⟩, ⟨456, true, (48657/125000)⟩, ⟨256, true, (81773/250000)⟩, ⟨25, false, (433743/1000000)⟩, ⟨245, false, (125331/200000)⟩, ⟨145, true, (873/3125)⟩, ⟨125, true, (190257/250000)⟩, ⟨17, true, (76457/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨249, true, (31283/40000)⟩, ⟨256, true, (81773/250000)⟩, ⟨25, false, (433743/1000000)⟩, ⟨245, false, (125331/200000)⟩, ⟨246, true, (214701/500000)⟩, ⟨27, false, (116179/500000)⟩, ⟨124, false, (86101/100000)⟩, ⟨15, true, (36443/62500)⟩, ⟨179, true, (105687/1000000)⟩, ⟨129, true, (29623/250000)⟩, ⟨157, true, (142377/500000)⟩, ⟨457, true, (121071/500000)⟩, ⟨569, false, (21657/62500)⟩, ⟨126, true, (175193/1000000)⟩, ⟨267, true, (30959/200000)⟩, ⟨16, true, (6541/40000)⟩, ⟨469, false, (195291/500000)⟩, ⟨46, true, (138987/500000)⟩, ⟨167, true, (16711/125000)⟩, ⟨149, true, (32299/250000)⟩, ⟨25, true, (353997/1000000)⟩, ⟨146, true, (145627/500000)⟩, ⟨247, false, (430507/1000000)⟩, ⟨124, true, (368307/500000)⟩, ⟨259, true, (716361/1000000)⟩, ⟨147, false, (13459/100000)⟩, ⟨267, false, (173051/1000000)⟩, ⟨127, false, (466793/1000000)⟩, ⟨156, false, (358977/1000000)⟩, ⟨246, false, (114447/250000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 8, 9, 10, 12, 16, 17, 18, 19, 26, 28, 30, 31, 32, 34, 35, 36, 38, 40, 42, 44, 47, 49, 50, 51, 54, 55, 58, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 108, [18, 24, 32, 9, 10, 36, 28], ⟨279, true, (371251/1000000)⟩⟩, ⟨.polynomial 109, [38, 41, 40, 24, 3, 26, 6], ⟨145, true, (64271/200000)⟩⟩, ⟨.polynomial 41, [3, 21, 38, 0, 26, 23, 14], ⟨124, true, (405163/500000)⟩⟩, ⟨.polynomial 110, [23, 37, 40, 20, 42, 7, 8], ⟨456, true, (53101/125000)⟩⟩, ⟨.polynomial 42, [37, 8, 13, 0, 28, 25, 20], ⟨125, true, (765303/1000000)⟩⟩, ⟨.polynomial 42, [38, 9, 14, 1, 29, 26, 35], ⟨469, true, (356133/1000000)⟩⟩, ⟨.polynomial 43, [1, 40, 19, 17, 7, 41, 34], ⟨247, true, (401179/1000000)⟩⟩, ⟨.polynomial 44, [40, 0, 16, 18, 31, 42, 37], ⟨479, true, (15801/100000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (15801/100000)⟩, ⟨247, true, (401179/1000000)⟩, ⟨469, true, (356133/1000000)⟩, ⟨125, true, (765303/1000000)⟩, ⟨456, true, (53101/125000)⟩, ⟨124, true, (405163/500000)⟩, ⟨145, true, (64271/200000)⟩, ⟨279, true, (371251/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [20, 30, 44, 19, 32, 42, 9], ⟨479, false, (91771/500000)⟩⟩, ⟨.polynomial 45, [10, 1, 45, 20, 33, 43, 21], ⟨247, true, (203203/500000)⟩⟩, ⟨.polynomial 111, [7, 42, 31, 47, 23, 21, 39], ⟨157, true, (316453/1000000)⟩⟩, ⟨.polynomial 112, [5, 48, 47, 22, 11, 43, 40], ⟨579, true, (280419/1000000)⟩⟩, ⟨.polynomial 113, [18, 24, 33, 36, 16, 45, 25], ⟨459, false, (35513/125000)⟩⟩, ⟨.polynomial 114, [40, 25, 31, 37, 27, 46, 1], ⟨126, false, (45989/250000)⟩⟩, ⟨.polynomial 114, [41, 26, 27, 2, 28, 47, 38], ⟨167, false, (137119/1000000)⟩⟩, ⟨.polynomial 115, [20, 43, 52, 30, 54, 28, 33], ⟨25, false, (48537/125000)⟩⟩]
def state22 : List Endpoint := [⟨25, false, (48537/125000)⟩, ⟨167, false, (137119/1000000)⟩, ⟨126, false, (45989/250000)⟩, ⟨459, false, (35513/125000)⟩, ⟨579, true, (280419/1000000)⟩, ⟨157, true, (316453/1000000)⟩, ⟨247, true, (203203/500000)⟩, ⟨479, false, (91771/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 115, [36, 34, 53, 31, 55, 29, 44], ⟨27, true, (3431/15625)⟩⟩, ⟨.polynomial 116, [7, 48, 16, 38, 8, 3, 2], ⟨249, true, (408989/500000)⟩⟩, ⟨.polynomial 117, [29, 49, 6, 39, 9, 46, 5], ⟨167, true, (134827/1000000)⟩⟩, ⟨.polynomial 118, [31, 46, 55, 8, 43, 0, 20], ⟨179, false, (109249/1000000)⟩⟩, ⟨.polynomial 118, [21, 28, 56, 9, 44, 1, 47], ⟨569, true, (21501/62500)⟩⟩, ⟨.polynomial 119, [58, 59, 60, 30, 4, 54, 1], ⟨25, true, (4587/12500)⟩⟩, ⟨.polynomial 120, [46, 56, 4, 54, 9, 48, 25], ⟨679, true, (149251/1000000)⟩⟩, ⟨.polynomial 121, [1, 54, 30, 59, 64, 2, 53], ⟨69, true, (28677/200000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (28677/200000)⟩, ⟨679, true, (149251/1000000)⟩, ⟨25, true, (4587/12500)⟩, ⟨569, true, (21501/62500)⟩, ⟨179, false, (109249/1000000)⟩, ⟨167, true, (134827/1000000)⟩, ⟨249, true, (408989/500000)⟩, ⟨27, true, (3431/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨69, true, (28677/200000)⟩, ⟨679, true, (149251/1000000)⟩, ⟨25, true, (4587/12500)⟩, ⟨25, false, (48537/125000)⟩, ⟨569, false, (21657/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 8, 36, 60, 61, 63] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 122, [2, 1, 6, 0, 7, 5, 4], ⟨27, true, (221501/1000000)⟩⟩, ⟨.polynomial 52, [0, 8, 7], ⟨25, true, (407501/1000000)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (407501/1000000)⟩, ⟨27, true, (221501/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  exact false_of_endpoints (index := areaIndex (0,2,5))
    (l := 0) (u := 5) (low := (407501/1000000)) (high := (48537/125000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rpppmp
