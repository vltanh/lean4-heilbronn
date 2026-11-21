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

/-! The scalar contradiction of the HA/EF route Rppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppppm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (9,2,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb22 := (Bracket.fact (0,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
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
  have hf23 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb24 := (Bracket.fact (9,2,7) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,7,9⟩) ht24
      (by decide : Plucker.infer ⟨0,2,5,7,9⟩ tb24 = some (Bracket.fact (0,7,9) true))
  let tb25 := (Bracket.fact (0,7,9) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨369, false, (2232030824053/3451250000000)⟩, ⟨359, false, (189/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (587906070251/2750000000000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,6,9) false (2232030824053/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((2232030824053/3451250000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,6) true (587906070251/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-587906070251/2750000000000))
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(-1,[36, 467]), (1,[46, 367]), (-1,[67, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [[(1,[39, 479]), (-1,[49, 379]), (-1,[79, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (-1,[126, 34]), (1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 4 6 7
def clause : Clause := [[(-1,[46, 379]), (-1,[467, 39]), (-1,[67, 349]), (1,[47, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (1,[157, 39]), (-1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 3 7 9
def clause : Clause := [[(1,[37, 469]), (-1,[379, 46]), (-1,[79, 346]), (-1,[39, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 7 8 9
def clause : Clause := [[(1,[78, 469]), (-1,[789, 46]), (-1,[89, 467]), (-1,[79, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 2 3 7 9
def clause : Clause := [[(1,[237, 469]), (-1,[379, 246]), (-1,[279, 346]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [[(1,[357, 469]), (-1,[579, 346]), (-1,[379, 456]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (1,[45, 367]), (-1,[35, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 4 9
def clause : Clause := [[(-1,[34, 679]), (-1,[349, 67]), (1,[49, 367]), (-1,[39, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 4 8 9
def clause : Clause := [[(-1,[48, 679]), (-1,[489, 67]), (-1,[89, 467]), (1,[49, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (1,4,3,2,0) false (25281/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,4,7,9⟩
def clause : Clause := [[(-1,[34, 79]), (1,[37, 49]), (-1,[39, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,4,5,1,9⟩
def clause : Clause := [[(-1,[45, 19]), (-1,[14, 59]), (1,[49, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [[(1,[46, 79]), (-1,[47, 69]), (-1,[49, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(-1,[37, 467]), (1,[47, 367]), (-1,[67, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(1,[37, 479]), (-1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(-1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,3,1,7⟩
def clause : Clause := [[(-1,[23, 17]), (-1,[12, 37]), (1,[27, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(1,[36, 679]), (-1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(1,[46, 167]), (-1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [[(-1,[45, 179]), (-1,[459, 17]), (-1,[59, 147]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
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
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 54], ⟨367, false, (5987/25000)⟩⟩, ⟨.polynomial 1, [15, 53, 32], ⟨37, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [72, 65, 71, 69, 17], ⟨24, true, (217379/1000000)⟩⟩, ⟨.polynomial 3, [69, 56, 68, 63, 12], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 4, [68, 61, 67, 64, 14], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 5, [75, 47, 74, 52, 23], ⟨123, true, (30053/200000)⟩⟩, ⟨.polynomial 6, [76, 36, 71, 54, 13], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [0, 43, 72, 44, 24], ⟨389, true, (103849/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (103849/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (30053/200000)⟩, ⟨46, true, (68553/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨24, true, (217379/1000000)⟩, ⟨37, false, (46733/100000)⟩, ⟨367, false, (5987/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 36, 72, 45, 12], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 9, [0, 36, 71, 37, 22], ⟨489, true, (54257/500000)⟩⟩, ⟨.polynomial 10, [73, 34, 5, 35, 11], ⟨47, true, (923/6250)⟩⟩, ⟨.polynomial 11, [49, 39, 48, 40, 15], ⟨468, true, (609/6250)⟩⟩, ⟨.polynomial 12, [81, 44, 67, 6, 27], ⟨129, true, (34779/250000)⟩⟩, ⟨.polynomial 13, [9, 37, 67, 51, 12], ⟨46, true, (74991/500000)⟩⟩, ⟨.polynomial 14, [70, 45, 66, 47, 12], ⟨179, true, (111043/1000000)⟩⟩, ⟨.polynomial 15, [80, 42, 73, 51, 26], ⟨359, true, (149429/1000000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (149429/1000000)⟩, ⟨179, true, (111043/1000000)⟩, ⟨46, true, (74991/500000)⟩, ⟨129, true, (34779/250000)⟩, ⟨468, true, (609/6250)⟩, ⟨47, true, (923/6250)⟩, ⟨489, true, (54257/500000)⟩, ⟨48, true, (1736/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 47, 68, 52, 30], ⟨479, true, (149429/1000000)⟩⟩, ⟨.polynomial 17, [69, 9, 68, 48, 31], ⟨789, true, (111417/1000000)⟩⟩, ⟨.polynomial 18, [64, 14, 44, 88, 61, 85, 33], ⟨246, true, (51421/250000)⟩⟩, ⟨.polynomial 19, [4, 16, 60, 82, 6, 8, 30], ⟨127, true, (130133/1000000)⟩⟩, ⟨.polynomial 20, [14, 73, 63, 85, 69, 75, 38], ⟨136, true, (151439/1000000)⟩⟩, ⟨.polynomial 21, [75, 8, 73, 64, 74, 1, 40], ⟨679, true, (58821/500000)⟩⟩, ⟨.polynomial 22, [54, 90, 77, 71, 87, 65, 37], ⟨269, true, (150211/1000000)⟩⟩, ⟨.polynomial 23, [83, 55, 76, 58, 81, 2, 38], ⟨569, true, (177969/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (177969/1000000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨679, true, (58821/500000)⟩, ⟨136, true, (151439/1000000)⟩, ⟨127, true, (130133/1000000)⟩, ⟨246, true, (51421/250000)⟩, ⟨789, true, (111417/1000000)⟩, ⟨479, true, (149429/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 55, 48, 89, 78, 60, 26], ⟨47, true, (76371/500000)⟩⟩, ⟨.polynomial 25, [86, 56, 81, 9, 84, 57, 39], ⟨157, true, (111499/1000000)⟩⟩, ⟨.polynomial 26, [57, 12, 78, 64, 91, 50, 26], ⟨37, true, (24363/100000)⟩⟩, ⟨.polynomial 27, [9, 13, 78, 51, 79, 15, 27], ⟨78, true, (47813/250000)⟩⟩, ⟨.polynomial 28, [59, 9, 69, 66, 75, 52, 28], ⟨237, true, (22913/200000)⟩⟩, ⟨.polynomial 29, [50, 67, 60, 58, 13, 53, 29], ⟨357, true, (52669/500000)⟩⟩, ⟨.polynomial 30, [100, 50, 77, 87, 95, 73, 48], ⟨136, true, (172239/1000000)⟩⟩, ⟨.polynomial 31, [98, 53, 71, 85, 97, 55, 30], ⟨45, true, (363513/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (363513/1000000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨357, true, (52669/500000)⟩, ⟨237, true, (22913/200000)⟩, ⟨78, true, (47813/250000)⟩, ⟨37, true, (24363/100000)⟩, ⟨157, true, (111499/1000000)⟩, ⟨47, true, (76371/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 10, 68, 86, 97, 56, 43], ⟨367, true, (5629/40000)⟩⟩, ⟨.polynomial 33, [24, 11, 23, 87, 84, 57, 44], ⟨678, true, (104493/1000000)⟩⟩, ⟨.polynomial 34, [102, 87, 11], ⟨29, true, (336211/1000000)⟩⟩, ⟨.polynomial 35, [8, 49, 66], ⟨79, false, (5027/10000)⟩⟩, ⟨.polynomial 36, [96, 89, 12], ⟨59, true, (363969/1000000)⟩⟩, ⟨.polynomial 37, [91, 90, 15], ⟨79, true, (151821/500000)⟩⟩, ⟨.polynomial 38, [9, 79, 69], ⟨239, true, (60113/200000)⟩⟩, ⟨.polynomial 39, [72, 70, 24], ⟨139, true, (297043/1000000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (297043/1000000)⟩, ⟨239, true, (60113/200000)⟩, ⟨79, true, (151821/500000)⟩, ⟨59, true, (363969/1000000)⟩, ⟨79, false, (5027/10000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨678, true, (104493/1000000)⟩, ⟨367, true, (5629/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (297043/1000000)⟩, ⟨239, true, (60113/200000)⟩, ⟨79, true, (151821/500000)⟩, ⟨59, true, (363969/1000000)⟩, ⟨79, false, (5027/10000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨678, true, (104493/1000000)⟩, ⟨367, true, (5629/40000)⟩, ⟨45, true, (363513/1000000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨357, true, (52669/500000)⟩, ⟨78, true, (47813/250000)⟩, ⟨37, true, (24363/100000)⟩, ⟨157, true, (111499/1000000)⟩, ⟨47, true, (76371/500000)⟩, ⟨679, true, (58821/500000)⟩, ⟨479, true, (149429/1000000)⟩, ⟨179, true, (111043/1000000)⟩, ⟨46, true, (74991/500000)⟩, ⟨48, true, (1736/15625)⟩, ⟨389, true, (103849/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨24, true, (217379/1000000)⟩, ⟨367, false, (5987/25000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨359, false, (189/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨39, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 23, 25, 26, 31, 32, 33, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 71, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 88, 90, 91, 93, 94, 95, 96, 97, 99, 100, 102, 103, 105, 107, 108, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [43, 16, 15], ⟨469, true, (360071/1000000)⟩⟩, ⟨.polynomial 41, [68, 40], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 42, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 43, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [44, 62, 73, 80, 72, 3], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [45, 63, 74, 81, 8, 62, 23], ⟨679, true, (142071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [42, 55, 9, 19, 42], ⟨37, false, (6917/15625)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (6917/15625)⟩, ⟨679, true, (142071/1000000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨469, true, (360071/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [43, 56, 10, 20, 44, 3], ⟨17, false, (93513/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [44, 57, 11, 21, 30, 39], ⟨78, false, (213563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [45, 58, 12, 22, 18, 65, 56], ⟨457, true, (134009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [46, 59, 13, 23, 82, 63], ⟨479, true, (31167/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [47, 60, 14, 24, 75, 32], ⟨789, true, (57233/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [46, 58, 81, 31, 16, 59, 55], ⟨569, true, (967/5000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [47, 58, 81, 28, 36, 74], ⟨247, true, (125071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [47, 14, 79, 33, 87, 81], ⟨16, true, (18703/200000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (18703/200000)⟩, ⟨247, true, (125071/1000000)⟩, ⟨569, true, (967/5000)⟩, ⟨789, true, (57233/500000)⟩, ⟨479, true, (31167/200000)⟩, ⟨457, true, (134009/1000000)⟩, ⟨78, false, (213563/500000)⟩, ⟨17, false, (93513/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,9, true⟩, [48, 15, 80, 34, 51, 68], ⟨369, false, (572171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [49, 5, 19, 31, 93, 79, 18], ⟨237, true, (32693/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [49, 4, 82, 88, 55, 43], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [10, 13, 84, 3, 91, 33], ⟨46, true, (168587/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [24, 13, 84, 85, 32, 93], ⟨36, true, (86731/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [25, 14, 85, 86, 32, 84], ⟨68, true, (40943/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [26, 15, 86, 87, 98, 4, 23], ⟨236, true, (138387/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 7,8, false⟩, [27, 16, 87, 88, 13, 10], ⟨678, false, (247913/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, false, (247913/1000000)⟩, ⟨236, true, (138387/1000000)⟩, ⟨68, true, (40943/250000)⟩, ⟨36, true, (86731/500000)⟩, ⟨46, true, (168587/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨237, true, (32693/250000)⟩, ⟨369, false, (572171/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [52, 12, 80, 9, 81, 69, 64], ⟨167, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 38, 23, 83, 87, 80, 79], ⟨347, true, (68747/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [7, 67, 33, 36, 26, 68, 66], ⟨179, true, (118797/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [51, 20, 15, 70, 49, 102, 32], ⟨27, true, (82029/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [52, 21, 16, 71, 102, 7, 101], ⟨37, true, (143131/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, false⟩, [53, 22, 17, 72, 9, 100], ⟨47, true, (20021/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,8, false⟩, [54, 23, 18, 73, 49, 8, 93], ⟨78, true, (55297/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [55, 24, 19, 74, 93, 8, 32], ⟨237, true, (436/3125)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (436/3125)⟩, ⟨78, true, (55297/250000)⟩, ⟨47, true, (20021/125000)⟩, ⟨37, true, (143131/500000)⟩, ⟨27, true, (82029/500000)⟩, ⟨179, true, (118797/1000000)⟩, ⟨347, true, (68747/500000)⟩, ⟨167, true, (22547/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (436/3125)⟩, ⟨78, true, (55297/250000)⟩, ⟨47, true, (20021/125000)⟩, ⟨37, true, (143131/500000)⟩, ⟨27, true, (82029/500000)⟩, ⟨179, true, (118797/1000000)⟩, ⟨347, true, (68747/500000)⟩, ⟨167, true, (22547/200000)⟩, ⟨678, false, (247913/1000000)⟩, ⟨236, true, (138387/1000000)⟩, ⟨36, true, (86731/500000)⟩, ⟨369, false, (572171/1000000)⟩, ⟨16, true, (18703/200000)⟩, ⟨569, true, (967/5000)⟩, ⟨479, true, (31167/200000)⟩, ⟨457, true, (134009/1000000)⟩, ⟨17, false, (93513/200000)⟩, ⟨37, false, (6917/15625)⟩, ⟨679, true, (142071/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨678, true, (104493/1000000)⟩, ⟨367, true, (5629/40000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨389, true, (103849/1000000)⟩, ⟨367, false, (5987/25000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 37, 38, 39, 41, 52, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 96, 97, 98, 101, 102, 103, 104, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [28, 18, 14, 43, 28], ⟨479, false, (331919/1000000)⟩⟩, ⟨.polynomial 45, [66, 41], ⟨124, true, (508099/1000000)⟩⟩, ⟨.polynomial 0, [62, 26], ⟨39, true, (29623/40000)⟩⟩, ⟨.polynomial 46, [63, 26], ⟨89, true, (704343/1000000)⟩⟩, ⟨.polynomial 47, [71, 16, 59], ⟨12, true, (55903/200000)⟩⟩, ⟨.polynomial 48, [15, 17, 30], ⟨13, true, (27451/62500)⟩⟩, ⟨.polynomial 1, [43, 9, 53], ⟨79, false, (115017/250000)⟩⟩, ⟨.polynomial 49, [9, 69, 22], ⟨45, true, (387177/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (387177/1000000)⟩, ⟨79, false, (115017/250000)⟩, ⟨13, true, (27451/62500)⟩, ⟨12, true, (55903/200000)⟩, ⟨89, true, (704343/1000000)⟩, ⟨39, true, (29623/40000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨479, false, (331919/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [71, 67, 21], ⟨59, true, (1897/5000)⟩⟩, ⟨.polynomial 51, [21, 69, 16], ⟨17, true, (1197/4000)⟩⟩, ⟨.polynomial 52, [70, 69, 28], ⟨79, true, (328071/1000000)⟩⟩, ⟨.polynomial 53, [44, 12, 0], ⟨789, false, (81809/250000)⟩⟩, ⟨.polynomial 54, [12, 66, 59], ⟨239, true, (4069/12500)⟩⟩, ⟨.polynomial 55, [61, 60, 18], ⟨139, true, (304797/1000000)⟩⟩, ⟨.polynomial 56, [29, 57, 56], ⟨456, true, (320009/1000000)⟩⟩, ⟨.polynomial 57, [59, 58, 22], ⟨146, true, (59747/200000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (59747/200000)⟩, ⟨456, true, (320009/1000000)⟩, ⟨139, true, (304797/1000000)⟩, ⟨239, true, (4069/12500)⟩, ⟨789, false, (81809/250000)⟩, ⟨79, true, (328071/1000000)⟩, ⟨17, true, (1197/4000)⟩, ⟨59, true, (1897/5000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [84, 81, 11, 82, 54], ⟨24, true, (136/625)⟩⟩, ⟨.polynomial 58, [21, 76, 39, 77, 10], ⟨26, true, (50563/500000)⟩⟩, ⟨.polynomial 59, [35, 52, 15, 20, 7], ⟨34, false, (771007/1000000)⟩⟩, ⟨.polynomial 60, [22, 78, 16, 79, 12], ⟨36, true, (12973/62500)⟩⟩, ⟨.polynomial 61, [12, 81, 85, 11, 54], ⟨15, true, (356607/1000000)⟩⟩, ⟨.polynomial 62, [86, 81, 23, 33, 37], ⟨46, true, (21259/125000)⟩⟩, ⟨.polynomial 63, [87, 81, 0, 83, 56], ⟨16, true, (95741/1000000)⟩⟩, ⟨.polynomial 64, [25, 82, 87, 83, 16], ⟨46, true, (21583/125000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (21583/125000)⟩, ⟨16, true, (95741/1000000)⟩, ⟨46, true, (21259/125000)⟩, ⟨15, true, (356607/1000000)⟩, ⟨36, true, (12973/62500)⟩, ⟨34, false, (771007/1000000)⟩, ⟨26, true, (50563/500000)⟩, ⟨24, true, (136/625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [84, 20, 83, 25, 17], ⟨68, true, (18709/100000)⟩⟩, ⟨.polynomial 66, [93, 11, 19, 12, 62], ⟨123, true, (102057/500000)⟩⟩, ⟨.polynomial 6, [94, 52, 23, 84, 58], ⟨38, true, (104293/1000000)⟩⟩, ⟨.polynomial 7, [0, 78, 24, 79, 8], ⟨389, true, (23769/200000)⟩⟩, ⟨.polynomial 8, [94, 74, 20, 80, 57], ⟨48, true, (26499/200000)⟩⟩, ⟨.polynomial 9, [0, 74, 93, 75, 65], ⟨489, true, (111397/1000000)⟩⟩, ⟨.polynomial 67, [33, 73, 90, 36, 57], ⟨47, true, (82281/500000)⟩⟩, ⟨.polynomial 68, [48, 30, 0, 78, 20], ⟨347, false, (25077/62500)⟩⟩]
def state12 : List Endpoint := [⟨347, false, (25077/62500)⟩, ⟨47, true, (82281/500000)⟩, ⟨489, true, (111397/1000000)⟩, ⟨48, true, (26499/200000)⟩, ⟨389, true, (23769/200000)⟩, ⟨38, true, (104293/1000000)⟩, ⟨123, true, (102057/500000)⟩, ⟨68, true, (18709/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [22, 79, 21, 80, 49], ⟨179, true, (131787/1000000)⟩⟩, ⟨.polynomial 15, [30, 78, 24, 84, 67], ⟨359, true, (180691/1000000)⟩⟩, ⟨.polynomial 16, [98, 81, 23, 85, 71], ⟨479, true, (81093/500000)⟩⟩, ⟨.polynomial 20, [9, 94, 90, 32, 44, 96, 74], ⟨136, true, (87499/500000)⟩⟩, ⟨.polynomial 22, [22, 18, 97, 45, 33, 91, 74], ⟨269, true, (170557/1000000)⟩⟩, ⟨.polynomial 23, [100, 23, 96, 87, 28, 1, 75], ⟨569, true, (27273/125000)⟩⟩, ⟨.polynomial 69, [98, 24, 27, 2, 97, 86, 76], ⟨679, true, (143043/1000000)⟩⟩, ⟨.polynomial 70, [31, 86, 84, 42, 30, 45, 73], ⟨357, true, (136769/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (136769/1000000)⟩, ⟨679, true, (143043/1000000)⟩, ⟨569, true, (27273/125000)⟩, ⟨269, true, (170557/1000000)⟩, ⟨136, true, (87499/500000)⟩, ⟨479, true, (81093/500000)⟩, ⟨359, true, (180691/1000000)⟩, ⟨179, true, (131787/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨357, true, (136769/1000000)⟩, ⟨679, true, (143043/1000000)⟩, ⟨569, true, (27273/125000)⟩, ⟨269, true, (170557/1000000)⟩, ⟨479, true, (81093/500000)⟩, ⟨359, true, (180691/1000000)⟩, ⟨179, true, (131787/1000000)⟩, ⟨347, false, (25077/62500)⟩, ⟨489, true, (111397/1000000)⟩, ⟨48, true, (26499/200000)⟩, ⟨389, true, (23769/200000)⟩, ⟨38, true, (104293/1000000)⟩, ⟨68, true, (18709/100000)⟩, ⟨46, true, (21583/125000)⟩, ⟨16, true, (95741/1000000)⟩, ⟨15, true, (356607/1000000)⟩, ⟨36, true, (12973/62500)⟩, ⟨26, true, (50563/500000)⟩, ⟨24, true, (136/625)⟩, ⟨146, true, (59747/200000)⟩, ⟨456, true, (320009/1000000)⟩, ⟨139, true, (304797/1000000)⟩, ⟨239, true, (4069/12500)⟩, ⟨789, false, (81809/250000)⟩, ⟨79, true, (328071/1000000)⟩, ⟨17, true, (1197/4000)⟩, ⟨79, false, (115017/250000)⟩, ⟨89, true, (704343/1000000)⟩, ⟨39, true, (29623/40000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨37, true, (143131/500000)⟩, ⟨167, true, (22547/200000)⟩, ⟨678, false, (247913/1000000)⟩, ⟨369, false, (572171/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 37, 38, 43, 47, 48, 51, 59, 60, 61, 62, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [13, 54, 50, 28, 66, 57, 33], ⟨47, true, (183903/1000000)⟩⟩, ⟨.polynomial 25, [16, 55, 26, 6, 69, 22, 45], ⟨157, true, (137707/1000000)⟩⟩, ⟨.polynomial 30, [75, 50, 24, 16, 30, 63, 48], ⟨136, true, (188831/1000000)⟩⟩, ⟨.polynomial 32, [75, 4, 60, 69, 31, 53, 44], ⟨367, true, (77223/500000)⟩⟩, ⟨.polynomial 33, [13, 5, 12, 70, 31, 54, 45], ⟨678, true, (56483/500000)⟩⟩, ⟨.polynomial 71, [58, 1, 61, 55, 63, 54, 37], ⟨345, true, (3991/31250)⟩⟩, ⟨.polynomial 72, [64, 66, 69, 60, 70, 10, 29], ⟨234, true, (98953/1000000)⟩⟩, ⟨.polynomial 73, [43, 44, 51], ⟨239, false, (752119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨239, false, (752119/1000000)⟩, ⟨234, true, (98953/1000000)⟩, ⟨345, true, (3991/31250)⟩, ⟨678, true, (56483/500000)⟩, ⟨367, true, (77223/500000)⟩, ⟨136, true, (188831/1000000)⟩, ⟨157, true, (137707/1000000)⟩, ⟨47, true, (183903/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [25, 73, 11], ⟨29, true, (364683/1000000)⟩⟩, ⟨.polynomial 74, [25, 53, 74], ⟨369, false, (269381/500000)⟩⟩, ⟨.polynomial 75, [9, 51, 34], ⟨479, false, (81839/250000)⟩⟩, ⟨.polynomial 36, [80, 76, 13], ⟨59, true, (50523/125000)⟩⟩, ⟨.polynomial 76, [26, 78, 43], ⟨17, true, (75369/250000)⟩⟩, ⟨.polynomial 37, [79, 78, 14], ⟨79, true, (329043/1000000)⟩⟩, ⟨.polynomial 77, [21, 68, 3], ⟨349, false, (158897/250000)⟩⟩, ⟨.polynomial 39, [70, 69, 21], ⟨139, true, (317787/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (317787/1000000)⟩, ⟨349, false, (158897/250000)⟩, ⟨79, true, (329043/1000000)⟩, ⟨17, true, (75369/250000)⟩, ⟨59, true, (50523/125000)⟩, ⟨479, false, (81839/250000)⟩, ⟨369, false, (269381/500000)⟩, ⟨29, true, (364683/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [66, 20, 17], ⟨469, true, (398229/1000000)⟩⟩, ⟨.polynomial 41, [4, 64], ⟨127, true, (21719/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [65, 79, 32, 35, 46, 40, 2], ⟨369, true, (51277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [66, 80, 33, 36, 5, 79, 25], ⟨679, true, (1527/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [64, 1, 85, 36, 64], ⟨36, false, (168057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, true⟩, [65, 2, 86, 37, 93, 62], ⟨46, false, (304769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [66, 76, 8, 52, 66], ⟨37, false, (417287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [67, 77, 9, 53, 68, 57], ⟨17, false, (446689/1000000)⟩⟩]
def state16 : List Endpoint := [⟨17, false, (446689/1000000)⟩, ⟨37, false, (417287/1000000)⟩, ⟨46, false, (304769/1000000)⟩, ⟨36, false, (168057/500000)⟩, ⟨679, true, (1527/10000)⟩, ⟨369, true, (51277/125000)⟩, ⟨127, true, (21719/125000)⟩, ⟨469, true, (398229/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [68, 78, 10, 54, 35, 64], ⟨78, false, (197439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [69, 79, 11, 55, 95, 82], ⟨479, true, (162439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [70, 80, 12, 56, 53, 36], ⟨789, true, (62317/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [69, 78, 14, 26, 45, 56], ⟨247, true, (18871/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [70, 79, 15, 27, 100, 87], ⟨347, true, (28569/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [70, 12, 94, 42, 100, 96], ⟨16, true, (24007/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [71, 4, 16, 29, 48, 21], ⟨27, true, (16521/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,9, true⟩, [72, 5, 17, 30, 72], ⟨479, false, (20399/62500)⟩⟩]
def state17 : List Endpoint := [⟨479, false, (20399/62500)⟩, ⟨27, true, (16521/100000)⟩, ⟨16, true, (24007/250000)⟩, ⟨347, true, (28569/200000)⟩, ⟨247, true, (18871/125000)⟩, ⟨789, true, (62317/500000)⟩, ⟨479, true, (162439/1000000)⟩, ⟨78, false, (197439/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [8, 63, 98, 2, 103, 31], ⟨46, true, (23003/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,4, false⟩, [9, 64, 99, 3, 105, 92, 4], ⟨346, true, (48087/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [60, 14, 99, 100, 3, 25], ⟨26, true, (53557/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [61, 15, 100, 101, 12, 89], ⟨367, false, (28723/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,9, true⟩, [62, 16, 101, 102, 77, 4], ⟨469, false, (70747/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 7,8, false⟩, [63, 17, 102, 103, 12, 10], ⟨678, false, (5251/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [77, 12, 98, 10, 99, 57, 86], ⟨167, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [77, 37, 21, 101, 32, 33, 98], ⟨347, true, (142897/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (142897/1000000)⟩, ⟨167, true, (114829/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨469, false, (70747/125000)⟩, ⟨367, false, (28723/125000)⟩, ⟨26, true, (53557/500000)⟩, ⟨346, true, (48087/200000)⟩, ⟨46, true, (23003/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (142897/1000000)⟩, ⟨167, true, (114829/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨469, false, (70747/125000)⟩, ⟨367, false, (28723/125000)⟩, ⟨26, true, (53557/500000)⟩, ⟨346, true, (48087/200000)⟩, ⟨46, true, (23003/125000)⟩, ⟨16, true, (24007/250000)⟩, ⟨479, true, (162439/1000000)⟩, ⟨78, false, (197439/500000)⟩, ⟨37, false, (417287/1000000)⟩, ⟨46, false, (304769/1000000)⟩, ⟨36, false, (168057/500000)⟩, ⟨679, true, (1527/10000)⟩, ⟨369, true, (51277/125000)⟩, ⟨349, false, (158897/250000)⟩, ⟨59, true, (50523/125000)⟩, ⟨369, false, (269381/500000)⟩, ⟨239, false, (752119/1000000)⟩, ⟨345, true, (3991/31250)⟩, ⟨678, true, (56483/500000)⟩, ⟨367, true, (77223/500000)⟩, ⟨136, true, (188831/1000000)⟩, ⟨47, true, (183903/1000000)⟩, ⟨357, true, (136769/1000000)⟩, ⟨269, true, (170557/1000000)⟩, ⟨489, true, (111397/1000000)⟩, ⟨48, true, (26499/200000)⟩, ⟨389, true, (23769/200000)⟩, ⟨68, true, (18709/100000)⟩, ⟨36, true, (12973/62500)⟩, ⟨456, true, (320009/1000000)⟩, ⟨89, true, (704343/1000000)⟩, ⟨39, true, (29623/40000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 17, 18, 19, 20, 21, 25, 28, 30, 32, 34, 35, 36, 37, 39, 40, 43, 48, 49, 50, 52, 56, 60, 67, 68, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [18, 14, 51, 22, 20, 32, 49], ⟨457, true, (17753/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [4, 15, 10, 48, 68, 32, 35], ⟨37, true, (19717/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,8, false⟩, [5, 16, 11, 49, 30, 32, 35], ⟨78, true, (242129/1000000)⟩⟩, ⟨.polynomial 0, [65, 25], ⟨39, true, (94287/125000)⟩⟩, ⟨.polynomial 46, [66, 25], ⟨89, true, (44551/62500)⟩⟩, ⟨.polynomial 47, [10, 13, 62], ⟨12, true, (148071/500000)⟩⟩, ⟨.polynomial 78, [11, 67, 32], ⟨29, true, (370671/1000000)⟩⟩, ⟨.polynomial 79, [5, 71, 32], ⟨35, true, (545241/1000000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (545241/1000000)⟩, ⟨29, true, (370671/1000000)⟩, ⟨12, true, (148071/500000)⟩, ⟨89, true, (44551/62500)⟩, ⟨39, true, (94287/125000)⟩, ⟨78, true, (242129/1000000)⟩, ⟨37, true, (19717/62500)⟩, ⟨457, true, (17753/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [39, 16, 31], ⟨13, true, (492427/1000000)⟩⟩, ⟨.polynomial 1, [52, 7, 60], ⟨79, false, (215429/500000)⟩⟩, ⟨.polynomial 49, [34, 74, 9], ⟨45, true, (418927/1000000)⟩⟩, ⟨.polynomial 80, [51, 18, 72], ⟨469, false, (281153/500000)⟩⟩, ⟨.polynomial 51, [20, 74, 13], ⟨17, true, (303857/1000000)⟩⟩, ⟨.polynomial 52, [75, 74, 27], ⟨79, true, (3387/10000)⟩⟩, ⟨.polynomial 52, [4, 76, 75], ⟨679, false, (122429/500000)⟩⟩, ⟨.polynomial 53, [54, 12, 1], ⟨789, false, (147833/500000)⟩⟩]
def state20 : List Endpoint := [⟨789, false, (147833/500000)⟩, ⟨679, false, (122429/500000)⟩, ⟨79, true, (3387/10000)⟩, ⟨17, true, (303857/1000000)⟩, ⟨469, false, (281153/500000)⟩, ⟨45, true, (418927/1000000)⟩, ⟨79, false, (215429/500000)⟩, ⟨13, true, (492427/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [64, 63, 17], ⟨146, true, (300829/1000000)⟩⟩, ⟨.polynomial 81, [5, 64, 31], ⟨479, false, (158303/500000)⟩⟩, ⟨.polynomial 82, [86, 5, 12, 16, 62], ⟨27, true, (184371/1000000)⟩⟩, ⟨.polynomial 58, [0, 80, 12, 81, 9], ⟨26, true, (29951/250000)⟩⟩, ⟨.polynomial 59, [31, 60, 16, 44, 6], ⟨34, false, (312259/500000)⟩⟩, ⟨.polynomial 60, [19, 82, 17, 83, 11], ⟨36, true, (230907/1000000)⟩⟩, ⟨.polynomial 63, [88, 83, 29, 85, 62], ⟨16, true, (97287/1000000)⟩⟩, ⟨.polynomial 6, [91, 52, 19, 83, 42], ⟨38, true, (26991/250000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (26991/250000)⟩, ⟨16, true, (97287/1000000)⟩, ⟨36, true, (230907/1000000)⟩, ⟨34, false, (312259/500000)⟩, ⟨26, true, (29951/250000)⟩, ⟨27, true, (184371/1000000)⟩, ⟨479, false, (158303/500000)⟩, ⟨146, true, (300829/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [16, 78, 0, 44, 3], ⟨358, true, (12909/125000)⟩⟩, ⟨.polynomial 84, [16, 79, 1, 80, 4], ⟨138, true, (149709/1000000)⟩⟩, ⟨.polynomial 7, [2, 79, 22, 80, 5], ⟨389, true, (150047/1000000)⟩⟩, ⟨.polynomial 85, [94, 54, 92, 81, 43], ⟨48, true, (18891/125000)⟩⟩, ⟨.polynomial 9, [0, 77, 93, 78, 70], ⟨489, true, (28477/250000)⟩⟩, ⟨.polynomial 13, [7, 76, 91, 35, 33], ⟨46, true, (38153/200000)⟩⟩, ⟨.polynomial 86, [92, 45, 91, 52, 43], ⟨679, true, (156237/1000000)⟩⟩, ⟨.polynomial 87, [8, 78, 93, 14, 43], ⟨167, true, (30371/250000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (30371/250000)⟩, ⟨679, true, (156237/1000000)⟩, ⟨46, true, (38153/200000)⟩, ⟨489, true, (28477/250000)⟩, ⟨48, true, (18891/125000)⟩, ⟨389, true, (150047/1000000)⟩, ⟨138, true, (149709/1000000)⟩, ⟨358, true, (12909/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨167, true, (30371/250000)⟩, ⟨679, true, (156237/1000000)⟩, ⟨46, true, (38153/200000)⟩, ⟨489, true, (28477/250000)⟩, ⟨48, true, (18891/125000)⟩, ⟨389, true, (150047/1000000)⟩, ⟨138, true, (149709/1000000)⟩, ⟨358, true, (12909/125000)⟩, ⟨38, true, (26991/250000)⟩, ⟨16, true, (97287/1000000)⟩, ⟨36, true, (230907/1000000)⟩, ⟨26, true, (29951/250000)⟩, ⟨479, false, (158303/500000)⟩, ⟨789, false, (147833/500000)⟩, ⟨679, false, (122429/500000)⟩, ⟨79, true, (3387/10000)⟩, ⟨17, true, (303857/1000000)⟩, ⟨45, true, (418927/1000000)⟩, ⟨79, false, (215429/500000)⟩, ⟨29, true, (370671/1000000)⟩, ⟨89, true, (44551/62500)⟩, ⟨39, true, (94287/125000)⟩, ⟨78, true, (242129/1000000)⟩, ⟨37, true, (19717/62500)⟩, ⟨347, true, (142897/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨367, false, (28723/125000)⟩, ⟨479, true, (162439/1000000)⟩, ⟨78, false, (197439/500000)⟩, ⟨37, false, (417287/1000000)⟩, ⟨59, true, (50523/125000)⟩, ⟨369, false, (269381/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22, 25, 27, 28, 29, 30, 32, 34, 36, 41, 42, 43, 49, 50, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [23, 43, 58, 24, 26], ⟨47, true, (92757/500000)⟩⟩, ⟨.polynomial 68, [30, 13, 0, 48, 16], ⟨347, false, (339129/1000000)⟩⟩, ⟨.polynomial 14, [18, 49, 17, 50, 31], ⟨179, true, (28641/200000)⟩⟩, ⟨.polynomial 88, [61, 30, 18, 46, 17], ⟨47, true, (95169/500000)⟩⟩, ⟨.polynomial 16, [64, 51, 19, 53, 43], ⟨479, true, (164949/1000000)⟩⟩, ⟨.polynomial 17, [20, 10, 25, 52, 44], ⟨789, true, (139531/1000000)⟩⟩, ⟨.polynomial 89, [56, 21, 9, 29, 11, 2, 34], ⟨349, true, (30387/125000)⟩⟩, ⟨.polynomial 24, [9, 54, 50, 28, 65, 0, 38], ⟨47, true, (205097/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (205097/1000000)⟩, ⟨349, true, (30387/125000)⟩, ⟨789, true, (139531/1000000)⟩, ⟨479, true, (164949/1000000)⟩, ⟨47, true, (95169/500000)⟩, ⟨179, true, (28641/200000)⟩, ⟨347, false, (339129/1000000)⟩, ⟨47, true, (92757/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 90, [25, 5, 53, 24, 38, 52, 45], ⟨157, true, (149929/1000000)⟩⟩, ⟨.polynomial 32, [71, 10, 2, 67, 30, 52, 46], ⟨367, true, (40793/250000)⟩⟩, ⟨.polynomial 71, [56, 0, 17, 53, 60, 52, 35], ⟨345, true, (9947/62500)⟩⟩, ⟨.polynomial 72, [61, 63, 66, 58, 67, 6, 24], ⟨234, true, (27597/250000)⟩⟩, ⟨.polynomial 73, [46, 31, 51], ⟨239, false, (717659/1000000)⟩⟩, ⟨.polynomial 74, [23, 52, 70], ⟨369, false, (515423/1000000)⟩⟩, ⟨.polynomial 91, [51, 44, 47], ⟨45, false, (342073/500000)⟩⟩, ⟨.polynomial 75, [7, 30, 10], ⟨49, true, (354373/500000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (354373/500000)⟩, ⟨45, false, (342073/500000)⟩, ⟨369, false, (515423/1000000)⟩, ⟨239, false, (717659/1000000)⟩, ⟨234, true, (27597/250000)⟩, ⟨345, true, (9947/62500)⟩, ⟨367, true, (40793/250000)⟩, ⟨157, true, (149929/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [8, 53, 31], ⟨479, false, (295533/1000000)⟩⟩, ⟨.polynomial 76, [26, 75, 17], ⟨17, true, (311771/1000000)⟩⟩, ⟨.polynomial 37, [76, 75, 19], ⟨79, true, (342237/1000000)⟩⟩, ⟨.polynomial 92, [41, 0, 13], ⟨89, true, (723897/1000000)⟩⟩, ⟨.polynomial 77, [18, 67, 3], ⟨349, false, (270831/500000)⟩⟩, ⟨.polynomial 40, [64, 16, 22], ⟨469, true, (207093/500000)⟩⟩, ⟨.polynomial 41, [4, 63], ⟨127, true, (35937/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [64, 76, 32, 34, 4, 75, 20], ⟨679, true, (80179/500000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (80179/500000)⟩, ⟨127, true, (35937/200000)⟩, ⟨469, true, (207093/500000)⟩, ⟨349, false, (270831/500000)⟩, ⟨89, true, (723897/1000000)⟩, ⟨79, true, (342237/1000000)⟩, ⟨17, true, (311771/1000000)⟩, ⟨479, false, (295533/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨679, true, (80179/500000)⟩, ⟨127, true, (35937/200000)⟩, ⟨469, true, (207093/500000)⟩, ⟨349, false, (270831/500000)⟩, ⟨89, true, (723897/1000000)⟩, ⟨79, true, (342237/1000000)⟩, ⟨17, true, (311771/1000000)⟩, ⟨49, true, (354373/500000)⟩, ⟨45, false, (342073/500000)⟩, ⟨369, false, (515423/1000000)⟩, ⟨239, false, (717659/1000000)⟩, ⟨234, true, (27597/250000)⟩, ⟨345, true, (9947/62500)⟩, ⟨157, true, (149929/1000000)⟩, ⟨47, true, (205097/1000000)⟩, ⟨349, true, (30387/125000)⟩, ⟨167, true, (30371/250000)⟩, ⟨46, true, (38153/200000)⟩, ⟨489, true, (28477/250000)⟩, ⟨48, true, (18891/125000)⟩, ⟨389, true, (150047/1000000)⟩, ⟨138, true, (149709/1000000)⟩, ⟨38, true, (26991/250000)⟩, ⟨36, true, (230907/1000000)⟩, ⟨79, false, (215429/500000)⟩, ⟨39, true, (94287/125000)⟩, ⟨78, true, (242129/1000000)⟩, ⟨37, true, (19717/62500)⟩, ⟨19, false, (249/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 24, 26, 27, 28, 29, 30, 32, 34, 42, 45, 46, 47, 56, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 74, 75, 78, 80, 81, 82, 83, 85, 86, 87] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [33, 39, 5, 27, 33], ⟨37, false, (404093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,4, true⟩, [34, 40, 6, 28, 49, 32], ⟨47, false, (36093/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [35, 41, 7, 29, 36, 30], ⟨17, false, (216193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [36, 42, 8, 30, 25, 33], ⟨78, false, (377963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [37, 43, 9, 31, 23, 44, 22], ⟨478, true, (107299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [38, 44, 10, 32, 12, 20], ⟨479, true, (177653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [38, 42, 12, 20, 54, 47], ⟨347, true, (155281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 43, 13, 21, 29, 47, 28], ⟨378, true, (55147/500000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (55147/500000)⟩, ⟨347, true, (155281/1000000)⟩, ⟨479, true, (177653/1000000)⟩, ⟨478, true, (107299/1000000)⟩, ⟨78, false, (377963/1000000)⟩, ⟨17, false, (216193/500000)⟩, ⟨47, false, (36093/125000)⟩, ⟨37, false, (404093/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [39, 10, 52, 25, 55, 54], ⟨16, true, (49017/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,9, true⟩, [40, 3, 14, 23, 40], ⟨479, false, (72999/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,4, false⟩, [7, 26, 55, 1, 58, 51, 3], ⟨346, true, (50553/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [35, 11, 55, 56, 37, 15], ⟨68, true, (41703/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [36, 12, 56, 57, 11, 51], ⟨367, false, (104787/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [37, 13, 57, 58, 35, 5, 33], ⟨368, true, (2351/20000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,9, true⟩, [38, 14, 58, 59, 45, 4], ⟨469, false, (540021/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [44, 28, 16, 57, 26, 27, 56], ⟨347, true, (157551/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (157551/1000000)⟩, ⟨469, false, (540021/1000000)⟩, ⟨368, true, (2351/20000)⟩, ⟨367, false, (104787/500000)⟩, ⟨68, true, (41703/200000)⟩, ⟨346, true, (50553/200000)⟩, ⟨479, false, (72999/250000)⟩, ⟨16, true, (49017/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [1, 16, 10, 51, 64, 39, 41], ⟨37, true, (336479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,8, false⟩, [2, 17, 11, 52, 36, 5, 21], ⟨78, true, (134323/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,8, false⟩, [3, 18, 12, 53, 58, 4, 38], ⟨378, true, (1109/10000)⟩⟩, ⟨.polynomial 1, [2, 24, 58], ⟨39, true, (192929/250000)⟩⟩, ⟨.polynomial 1, [53, 3, 59], ⟨79, false, (409851/1000000)⟩⟩, ⟨.polynomial 93, [35, 26, 15], ⟨49, true, (724987/1000000)⟩⟩, ⟨.polynomial 52, [67, 66, 22], ⟨79, true, (173179/500000)⟩⟩, ⟨.polynomial 52, [2, 68, 67], ⟨679, false, (223851/1000000)⟩⟩]
def state28 : List Endpoint := [⟨679, false, (223851/1000000)⟩, ⟨79, true, (173179/500000)⟩, ⟨49, true, (724987/1000000)⟩, ⟨79, false, (409851/1000000)⟩, ⟨39, true, (192929/250000)⟩, ⟨378, true, (1109/10000)⟩, ⟨78, true, (134323/500000)⟩, ⟨37, true, (336479/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨679, false, (223851/1000000)⟩, ⟨79, true, (173179/500000)⟩, ⟨49, true, (724987/1000000)⟩, ⟨79, false, (409851/1000000)⟩, ⟨39, true, (192929/250000)⟩, ⟨378, true, (1109/10000)⟩, ⟨78, true, (134323/500000)⟩, ⟨37, true, (336479/1000000)⟩, ⟨347, true, (157551/1000000)⟩, ⟨367, false, (104787/500000)⟩, ⟨346, true, (50553/200000)⟩, ⟨478, true, (107299/1000000)⟩, ⟨78, false, (377963/1000000)⟩, ⟨47, false, (36093/125000)⟩, ⟨37, false, (404093/1000000)⟩, ⟨349, false, (270831/500000)⟩, ⟨45, false, (342073/500000)⟩, ⟨369, false, (515423/1000000)⟩, ⟨239, false, (717659/1000000)⟩, ⟨47, true, (205097/1000000)⟩, ⟨349, true, (30387/125000)⟩, ⟨489, true, (28477/250000)⟩, ⟨389, true, (150047/1000000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 19, 20, 22, 23, 27, 32, 33, 34, 38, 39, 42, 44, 55, 57, 59, 61, 62, 63, 64, 67, 68, 69, 72, 73] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 59, [14, 23, 4, 19, 1], ⟨34, false, (104453/200000)⟩⟩, ⟨.polynomial 60, [8, 32, 5, 33, 4], ⟨36, true, (125731/500000)⟩⟩, ⟨.polynomial 6, [36, 24, 6, 32, 20], ⟨38, true, (119449/1000000)⟩⟩, ⟨.polynomial 7, [0, 23, 7, 32, 2], ⟨389, true, (193019/1000000)⟩⟩, ⟨.polynomial 85, [37, 25, 6, 33, 19], ⟨48, true, (36793/200000)⟩⟩, ⟨.polynomial 9, [0, 31, 7, 32, 21], ⟨489, true, (123559/1000000)⟩⟩, ⟨.polynomial 13, [4, 31, 38, 16, 15], ⟨46, true, (111877/500000)⟩⟩, ⟨.polynomial 67, [14, 32, 39, 15, 16], ⟨47, true, (219229/1000000)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (219229/1000000)⟩, ⟨46, true, (111877/500000)⟩, ⟨489, true, (123559/1000000)⟩, ⟨48, true, (36793/200000)⟩, ⟨389, true, (193019/1000000)⟩, ⟨38, true, (119449/1000000)⟩, ⟨36, true, (125731/500000)⟩, ⟨34, false, (104453/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 94, [15, 19, 0, 13, 20], ⟨347, true, (159847/1000000)⟩⟩, ⟨.polynomial 68, [1, 37, 10, 0, 23], ⟨479, true, (187463/1000000)⟩⟩, ⟨.polynomial 95, [16, 38, 11, 15, 24], ⟨789, true, (78441/500000)⟩⟩, ⟨.polynomial 88, [43, 1, 12, 36, 11], ⟨47, true, (110889/500000)⟩⟩, ⟨.polynomial 88, [44, 2, 13, 37, 25], ⟨679, true, (34387/200000)⟩⟩, ⟨.polynomial 96, [1, 2, 14, 24, 25], ⟨479, true, (9519/50000)⟩⟩, ⟨.polynomial 89, [43, 15, 8, 21, 10, 2, 26], ⟨349, true, (308479/1000000)⟩⟩, ⟨.polynomial 24, [8, 43, 40, 19, 47, 0, 32], ⟨47, true, (235277/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (235277/1000000)⟩, ⟨349, true, (308479/1000000)⟩, ⟨479, true, (9519/50000)⟩, ⟨679, true, (34387/200000)⟩, ⟨47, true, (110889/500000)⟩, ⟨789, true, (78441/500000)⟩, ⟨479, true, (187463/1000000)⟩, ⟨347, true, (159847/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨47, true, (235277/1000000)⟩, ⟨349, true, (308479/1000000)⟩, ⟨479, true, (9519/50000)⟩, ⟨679, true, (34387/200000)⟩, ⟨79, true, (173179/500000)⟩, ⟨37, true, (336479/1000000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 17, 23, 39, 40, 41, 44, 47, 48] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 75, [0, 4, 2], ⟨49, true, (154403/200000)⟩⟩, ⟨.polynomial 37, [12, 11, 4], ⟨79, true, (71587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [9, 11, 0, 7, 1, 3], ⟨479, true, (217093/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,4, true⟩, [9, 0, 1, 3, 9], ⟨47, false, (132151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,9, false⟩, [10, 1, 2, 4, 10], ⟨79, false, (4837/12500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,7, true⟩, [0, 8, 15, 16, 1, 2], ⟨467, false, (17017/200000)⟩⟩]
def state31 : List Endpoint := [⟨467, false, (17017/200000)⟩, ⟨79, false, (4837/12500)⟩, ⟨47, false, (132151/500000)⟩, ⟨479, true, (217093/1000000)⟩, ⟨79, true, (71587/200000)⟩, ⟨49, true, (154403/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 14) (u := 0) (low := (93/1000)) (high := (17017/200000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppppm
