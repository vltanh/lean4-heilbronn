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

/-! The scalar contradiction of the HA/EF route Rmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmppmm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (9,2,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,7,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨456, false, (371374867742899/690250000000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,6) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [[(-1,[147, 568]), (1,[178, 456]), (-1,[478, 156]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (-1,[126, 568]), (1,[268, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(-1,[134, 67]), (-1,[147, 36]), (1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (-1,[568, 12]), (1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,5,1,6,8⟩
def clause : Clause := [[(1,[125, 268]), (-1,[256, 128]), (-1,[258, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [[(1,[235, 128]), (-1,[123, 258]), (-1,[238, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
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
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 37, 49, 38, 2], ⟨234, true, (48577/500000)⟩⟩, ⟨.polynomial 1, [67, 29, 64, 38, 6], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 2, [40, 30, 39, 33, 7], ⟨148, true, (14253/100000)⟩⟩, ⟨.polynomial 3, [64, 47, 62, 49, 19], ⟨157, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [68, 31, 59, 42, 16], ⟨137, true, (198163/1000000)⟩⟩, ⟨.polynomial 5, [53, 38, 48, 43, 14], ⟨146, true, (130489/1000000)⟩⟩, ⟨.polynomial 6, [52, 39, 49, 42, 15], ⟨156, true, (172429/1000000)⟩⟩, ⟨.polynomial 7, [57, 31, 48, 43, 14], ⟨139, true, (10349/50000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (10349/50000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (130489/1000000)⟩, ⟨137, true, (198163/1000000)⟩, ⟨157, true, (131143/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨234, true, (48577/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 68, 41, 77, 51, 73, 19], ⟨236, true, (30653/200000)⟩⟩, ⟨.polynomial 9, [52, 67, 27, 78, 51, 69, 20], ⟨268, true, (58971/500000)⟩⟩, ⟨.polynomial 10, [43, 67, 27, 75, 2, 70, 21], ⟨369, true, (35779/250000)⟩⟩, ⟨.polynomial 11, [74, 54, 41, 79, 71, 59, 18], ⟨46, true, (2887/25000)⟩⟩, ⟨.polynomial 12, [58, 49, 37, 11, 54, 51, 16], ⟨258, true, (1151/8000)⟩⟩, ⟨.polynomial 13, [75, 47, 40, 78, 68, 52, 16], ⟨47, true, (125117/1000000)⟩⟩, ⟨.polynomial 14, [74, 6, 66, 50, 71, 47, 28], ⟨569, true, (35779/250000)⟩⟩, ⟨.polynomial 15, [68, 7, 66, 48, 67, 10, 29], ⟨679, true, (96403/1000000)⟩⟩]
def state1 : List Endpoint := [⟨679, true, (96403/1000000)⟩, ⟨569, true, (35779/250000)⟩, ⟨47, true, (125117/1000000)⟩, ⟨258, true, (1151/8000)⟩, ⟨46, true, (2887/25000)⟩, ⟨369, true, (35779/250000)⟩, ⟨268, true, (58971/500000)⟩, ⟨236, true, (30653/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 43, 60, 78, 75, 64, 17], ⟨27, true, (173647/1000000)⟩⟩, ⟨.polynomial 17, [62, 44, 40, 65, 61, 11, 18], ⟨267, true, (18613/125000)⟩⟩, ⟨.polynomial 18, [53, 45, 41, 56, 52, 12, 19], ⟨367, true, (141839/1000000)⟩⟩, ⟨.polynomial 19, [46, 41, 45, 12, 16, 42, 19], ⟨178, true, (102667/1000000)⟩⟩, ⟨.polynomial 20, [85, 0, 81, 52, 84, 41, 23], ⟨78, true, (3789/31250)⟩⟩, ⟨.polynomial 21, [4, 80, 65], ⟨25, true, (359647/1000000)⟩⟩, ⟨.polynomial 22, [8, 81, 51], ⟨45, true, (311117/1000000)⟩⟩, ⟨.polynomial 23, [11, 79, 17], ⟨14, true, (338969/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (338969/1000000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨78, true, (3789/31250)⟩, ⟨178, true, (102667/1000000)⟩, ⟨367, true, (141839/1000000)⟩, ⟨267, true, (18613/125000)⟩, ⟨27, true, (173647/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 80, 17], ⟨15, true, (358429/1000000)⟩⟩, ⟨.polynomial 25, [85, 77, 10], ⟨59, true, (82279/250000)⟩⟩, ⟨.polynomial 26, [85, 5, 47], ⟨58, true, (19203/62500)⟩⟩, ⟨.polynomial 27, [80, 79, 11], ⟨79, true, (282403/1000000)⟩⟩, ⟨.polynomial 28, [19, 71, 61], ⟨123, true, (67853/200000)⟩⟩, ⟨.polynomial 29, [36, 72, 22], ⟨256, false, (573901/1000000)⟩⟩, ⟨.polynomial 30, [74, 12, 53], ⟨256, true, (41863/125000)⟩⟩, ⟨.polynomial 31, [74, 13, 50], ⟨127, true, (41863/125000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (41863/125000)⟩, ⟨256, true, (41863/125000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨79, true, (282403/1000000)⟩, ⟨58, true, (19203/62500)⟩, ⟨59, true, (82279/250000)⟩, ⟨15, true, (358429/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 22, 50], ⟨128, true, (151971/500000)⟩⟩, ⟨.polynomial 33, [67, 14, 56], ⟨356, true, (327839/1000000)⟩⟩, ⟨.polynomial 34, [63, 61, 30], ⟨145, true, (317143/1000000)⟩⟩, ⟨.polynomial 35, [10], ⟨13, true, (358429/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (682857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [53, 81, 96, 20, 12, 83], ⟨157, true, (141849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [49, 31, 94, 98, 103, 2], ⟨36, true, (125143/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [46, 32, 82, 8, 26, 6], ⟨268, true, (68609/500000)⟩⟩]
def state4 : List Endpoint := [⟨268, true, (68609/500000)⟩, ⟨36, true, (125143/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨145, true, (317143/1000000)⟩, ⟨356, true, (327839/1000000)⟩, ⟨128, true, (151971/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨268, true, (68609/500000)⟩, ⟨36, true, (125143/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨356, true, (327839/1000000)⟩, ⟨127, true, (41863/125000)⟩, ⟨256, true, (41863/125000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨79, true, (282403/1000000)⟩, ⟨58, true, (19203/62500)⟩, ⟨59, true, (82279/250000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨14, true, (338969/1000000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨178, true, (102667/1000000)⟩, ⟨267, true, (18613/125000)⟩, ⟨369, true, (35779/250000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (130489/1000000)⟩, ⟨148, true, (14253/100000)⟩, ⟨48, true, (1736/15625)⟩, ⟨234, true, (48577/500000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 29, 33, 34, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 92, 93, 94, 95, 96, 99, 100, 105, 106, 107, 108, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [30, 20, 57, 7, 24, 54, 53], ⟨346, true, (297/1250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [31, 21, 58, 8, 61, 48, 23], ⟨468, true, (112763/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [32, 22, 59, 9, 32], ⟨156, false, (205713/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [33, 5, 9, 61, 27, 57, 56], ⟨347, true, (72929/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [34, 6, 10, 62, 64, 51, 26], ⟨478, true, (12311/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [13, 49, 23, 63, 14, 32, 54], ⟨137, false, (522377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 8, 52, 54, 77, 76, 10], ⟨37, true, (336593/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [32, 9, 53, 55, 30, 18, 72], ⟨78, true, (171757/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (171757/1000000)⟩, ⟨37, true, (336593/1000000)⟩, ⟨137, false, (522377/1000000)⟩, ⟨478, true, (12311/125000)⟩, ⟨347, true, (72929/500000)⟩, ⟨156, false, (205713/500000)⟩, ⟨468, true, (112763/1000000)⟩, ⟨346, true, (297/1250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [33, 10, 54, 56, 7, 13, 57], ⟨367, true, (84437/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 11, 55, 57, 7, 52, 48], ⟨678, true, (32253/250000)⟩⟩, ⟨.polynomial 37, [11, 73, 29], ⟨39, true, (361259/1000000)⟩⟩, ⟨.polynomial 38, [79, 3, 53], ⟨58, true, (357757/1000000)⟩⟩, ⟨.polynomial 39, [69, 12, 51], ⟨128, true, (161609/500000)⟩⟩, ⟨.polynomial 40, [63, 4, 57], ⟨356, true, (177437/500000)⟩⟩, ⟨.polynomial 41, [62, 60, 16], ⟨145, true, (327849/1000000)⟩⟩, ⟨.polynomial 42, [17, 57, 32], ⟨158, true, (84379/250000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (84379/250000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨356, true, (177437/500000)⟩, ⟨128, true, (161609/500000)⟩, ⟨58, true, (357757/1000000)⟩, ⟨39, true, (361259/1000000)⟩, ⟨678, true, (32253/250000)⟩, ⟨367, true, (84437/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 43, [60, 58, 6], ⟨568, true, (78753/250000)⟩⟩, ⟨.polynomial 44, [87, 80, 6, 86, 50], ⟨36, true, (62771/500000)⟩⟩, ⟨.polynomial 0, [27, 70, 80, 71, 44], ⟨234, true, (26319/250000)⟩⟩, ⟨.polynomial 1, [90, 66, 34, 71, 47], ⟨48, true, (23491/200000)⟩⟩, ⟨.polynomial 2, [73, 67, 72, 5, 48], ⟨148, true, (152189/1000000)⟩⟩, ⟨.polynomial 4, [25, 67, 87, 74, 56], ⟨137, true, (103987/500000)⟩⟩, ⟨.polynomial 7, [31, 67, 78, 73, 52], ⟨139, true, (106829/500000)⟩⟩, ⟨.polynomial 45, [30, 62, 80, 6, 20], ⟨268, true, (146909/1000000)⟩⟩]
def state7 : List Endpoint := [⟨268, true, (146909/1000000)⟩, ⟨139, true, (106829/500000)⟩, ⟨137, true, (103987/500000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨48, true, (23491/200000)⟩, ⟨234, true, (26319/250000)⟩, ⟨36, true, (62771/500000)⟩, ⟨568, true, (78753/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [33, 93, 73, 40, 81, 94, 58], ⟨236, true, (173121/1000000)⟩⟩, ⟨.polynomial 46, [71, 13, 20, 38, 4, 93, 61], ⟨178, true, (29973/250000)⟩⟩, ⟨.polynomial 47, [79, 90, 72, 8, 22, 93, 20], ⟨46, true, (1984/15625)⟩⟩, ⟨.polynomial 48, [97, 84, 13, 100, 96, 36, 57], ⟨36, true, (135601/1000000)⟩⟩, ⟨.polynomial 49, [97, 15, 11, 101, 16, 85, 58], ⟨68, true, (55179/500000)⟩⟩, ⟨.polynomial 12, [88, 81, 13, 10, 16, 83, 32], ⟨258, true, (205011/1000000)⟩⟩, ⟨.polynomial 14, [99, 7, 93, 81, 42, 79, 67], ⟨569, true, (151119/1000000)⟩⟩, ⟨.polynomial 15, [95, 8, 41, 80, 94, 9, 68], ⟨679, true, (49603/500000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (49603/500000)⟩, ⟨569, true, (151119/1000000)⟩, ⟨258, true, (205011/1000000)⟩, ⟨68, true, (55179/500000)⟩, ⟨36, true, (135601/1000000)⟩, ⟨46, true, (1984/15625)⟩, ⟨178, true, (29973/250000)⟩, ⟨236, true, (173121/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (49603/500000)⟩, ⟨569, true, (151119/1000000)⟩, ⟨258, true, (205011/1000000)⟩, ⟨68, true, (55179/500000)⟩, ⟨36, true, (135601/1000000)⟩, ⟨46, true, (1984/15625)⟩, ⟨178, true, (29973/250000)⟩, ⟨236, true, (173121/1000000)⟩, ⟨268, true, (146909/1000000)⟩, ⟨137, true, (103987/500000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨48, true, (23491/200000)⟩, ⟨234, true, (26319/250000)⟩, ⟨568, true, (78753/250000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨58, true, (357757/1000000)⟩, ⟨367, true, (84437/500000)⟩, ⟨37, true, (336593/1000000)⟩, ⟨347, true, (72929/500000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, true, (41863/125000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨14, true, (338969/1000000)⟩, ⟨25, true, (359647/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (130489/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 20, 23, 25, 28, 34, 36, 39, 40, 41, 45, 46, 48, 52, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [26, 48, 59, 25, 68, 62, 29], ⟨27, true, (49269/250000)⟩⟩, ⟨.polynomial 17, [22, 49, 47, 63, 60, 29, 30], ⟨267, true, (79109/500000)⟩⟩, ⟨.polynomial 50, [72, 50, 26, 20, 22, 52, 33], ⟨47, true, (153877/1000000)⟩⟩, ⟨.polynomial 51, [15, 22, 57, 62, 26, 53, 38], ⟨357, true, (49957/500000)⟩⟩, ⟨.polynomial 21, [3, 72, 63], ⟨25, true, (95769/250000)⟩⟩, ⟨.polynomial 22, [2, 73, 55], ⟨45, true, (339877/1000000)⟩⟩, ⟨.polynomial 23, [11, 73, 34], ⟨14, true, (70093/200000)⟩⟩, ⟨.polynomial 25, [76, 71, 8], ⟨59, true, (337119/1000000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (337119/1000000)⟩, ⟨14, true, (70093/200000)⟩, ⟨45, true, (339877/1000000)⟩, ⟨25, true, (95769/250000)⟩, ⟨357, true, (49957/500000)⟩, ⟨47, true, (153877/1000000)⟩, ⟨267, true, (79109/500000)⟩, ⟨27, true, (49269/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [75, 11, 50], ⟨18, true, (148179/500000)⟩⟩, ⟨.polynomial 27, [74, 73, 9], ⟨79, true, (142603/500000)⟩⟩, ⟨.polynomial 28, [17, 68, 61], ⟨123, true, (359121/1000000)⟩⟩, ⟨.polynomial 30, [70, 9, 57], ⟨256, true, (172109/500000)⟩⟩, ⟨.polynomial 31, [70, 10, 55], ⟨127, true, (172109/500000)⟩⟩, ⟨.polynomial 32, [71, 21, 55], ⟨128, true, (332909/1000000)⟩⟩, ⟨.polynomial 33, [10, 30, 60], ⟨356, true, (90447/250000)⟩⟩, ⟨.polynomial 53, [34, 60, 21], ⟨158, true, (354741/1000000)⟩⟩]
def state10 : List Endpoint := [⟨158, true, (354741/1000000)⟩, ⟨356, true, (90447/250000)⟩, ⟨128, true, (332909/1000000)⟩, ⟨127, true, (172109/500000)⟩, ⟨256, true, (172109/500000)⟩, ⟨123, true, (359121/1000000)⟩, ⟨79, true, (142603/500000)⟩, ⟨18, true, (148179/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [30], ⟨134, false, (672151/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [54, 18, 81, 86, 12, 89], ⟨26, true, (46647/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [52, 45, 76, 6, 20, 4], ⟨268, true, (31849/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 46, 77, 7, 31, 74, 73], ⟨346, true, (61329/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [54, 47, 78, 8, 81, 69, 30], ⟨468, true, (58637/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 40, 8, 80, 33, 76, 75], ⟨347, true, (75021/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [44, 68, 20, 81, 11, 53, 73], ⟨137, false, (519159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 42, 32, 19, 76, 72, 33], ⟨478, true, (99747/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (99747/1000000)⟩, ⟨137, false, (519159/1000000)⟩, ⟨347, true, (75021/500000)⟩, ⟨468, true, (58637/500000)⟩, ⟨346, true, (61329/250000)⟩, ⟨268, true, (31849/200000)⟩, ⟨26, true, (46647/500000)⟩, ⟨134, false, (672151/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 43, 72, 74, 35, 39, 15], ⟨78, true, (1873/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 44, 73, 75, 5, 10, 76], ⟨367, true, (176491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 45, 74, 76, 5, 39, 68], ⟨678, true, (68079/500000)⟩⟩, ⟨.polynomial 54, [9, 91, 83], ⟨29, true, (139647/500000)⟩⟩, ⟨.polynomial 38, [96, 3, 73], ⟨58, true, (3733/10000)⟩⟩, ⟨.polynomial 39, [87, 10, 71], ⟨128, true, (69049/200000)⟩⟩, ⟨.polynomial 40, [26, 4, 76], ⟨356, true, (73881/200000)⟩⟩, ⟨.polynomial 43, [77, 76, 4], ⟨568, true, (161079/500000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (161079/500000)⟩, ⟨356, true, (73881/200000)⟩, ⟨128, true, (69049/200000)⟩, ⟨58, true, (3733/10000)⟩, ⟨29, true, (139647/500000)⟩, ⟨678, true, (68079/500000)⟩, ⟨367, true, (176491/1000000)⟩, ⟨78, true, (1873/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨568, true, (161079/500000)⟩, ⟨356, true, (73881/200000)⟩, ⟨128, true, (69049/200000)⟩, ⟨58, true, (3733/10000)⟩, ⟨29, true, (139647/500000)⟩, ⟨367, true, (176491/1000000)⟩, ⟨478, true, (99747/1000000)⟩, ⟨137, false, (519159/1000000)⟩, ⟨347, true, (75021/500000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨158, true, (354741/1000000)⟩, ⟨127, true, (172109/500000)⟩, ⟨256, true, (172109/500000)⟩, ⟨123, true, (359121/1000000)⟩, ⟨79, true, (142603/500000)⟩, ⟨59, true, (337119/1000000)⟩, ⟨14, true, (70093/200000)⟩, ⟨45, true, (339877/1000000)⟩, ⟨25, true, (95769/250000)⟩, ⟨258, true, (205011/1000000)⟩, ⟨36, true, (135601/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨37, true, (336593/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (130489/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 8, 9, 10, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 34, 36, 42, 46, 49, 51, 52, 54, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 55, [18, 65, 4, 70, 38], ⟨26, true, (18667/200000)⟩⟩, ⟨.polynomial 56, [13, 3, 20, 60, 36], ⟨268, true, (10269/62500)⟩⟩, ⟨.polynomial 0, [15, 56, 66, 57, 33], ⟨234, true, (107953/1000000)⟩⟩, ⟨.polynomial 1, [75, 53, 20, 57, 36], ⟨48, true, (61571/500000)⟩⟩, ⟨.polynomial 57, [17, 53, 15, 59, 40], ⟨137, true, (6613/31250)⟩⟩, ⟨.polynomial 7, [18, 53, 63, 58, 40], ⟨139, true, (107929/500000)⟩⟩, ⟨.polynomial 8, [19, 76, 58, 24, 65, 77, 45], ⟨236, true, (8961/50000)⟩⟩, ⟨.polynomial 46, [56, 10, 13, 34, 28, 76, 47], ⟨178, true, (122641/1000000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (122641/1000000)⟩, ⟨236, true, (8961/50000)⟩, ⟨139, true, (107929/500000)⟩, ⟨137, true, (6613/31250)⟩, ⟨48, true, (61571/500000)⟩, ⟨234, true, (107953/1000000)⟩, ⟨268, true, (10269/62500)⟩, ⟨26, true, (18667/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [63, 74, 57, 28, 16, 76, 15], ⟨46, true, (65157/500000)⟩⟩, ⟨.polynomial 48, [80, 68, 10, 82, 79, 22, 44], ⟨36, true, (139411/1000000)⟩⟩, ⟨.polynomial 49, [80, 12, 10, 83, 13, 69, 45], ⟨68, true, (7207/62500)⟩⟩, ⟨.polynomial 12, [72, 65, 21, 8, 13, 67, 20], ⟨258, true, (43287/200000)⟩⟩, ⟨.polynomial 14, [82, 6, 77, 65, 27, 64, 53], ⟨569, true, (152557/1000000)⟩⟩, ⟨.polynomial 15, [79, 7, 27, 65, 78, 8, 54], ⟨679, true, (12553/125000)⟩⟩, ⟨.polynomial 16, [32, 63, 74, 30, 83, 77, 44], ⟨27, true, (40579/200000)⟩⟩, ⟨.polynomial 17, [27, 64, 62, 78, 75, 44, 45], ⟨267, true, (15977/100000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (15977/100000)⟩, ⟨27, true, (40579/200000)⟩, ⟨679, true, (12553/125000)⟩, ⟨569, true, (152557/1000000)⟩, ⟨258, true, (43287/200000)⟩, ⟨68, true, (7207/62500)⟩, ⟨36, true, (139411/1000000)⟩, ⟨46, true, (65157/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [87, 65, 43, 24, 41, 67, 48], ⟨47, true, (38897/250000)⟩⟩, ⟨.polynomial 51, [14, 41, 72, 77, 30, 68, 53], ⟨357, true, (51227/500000)⟩⟩, ⟨.polynomial 21, [3, 87, 78], ⟨25, true, (77779/200000)⟩⟩, ⟨.polynomial 58, [18, 84, 76], ⟨29, true, (55867/200000)⟩⟩, ⟨.polynomial 59, [43, 89, 2], ⟨35, true, (532047/1000000)⟩⟩, ⟨.polynomial 22, [4, 90, 72], ⟨45, true, (85397/250000)⟩⟩, ⟨.polynomial 23, [13, 90, 51], ⟨14, true, (353803/1000000)⟩⟩, ⟨.polynomial 25, [93, 88, 10], ⟨59, true, (338557/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (338557/1000000)⟩, ⟨14, true, (353803/1000000)⟩, ⟨45, true, (85397/250000)⟩, ⟨35, true, (532047/1000000)⟩, ⟨29, true, (55867/200000)⟩, ⟨25, true, (77779/200000)⟩, ⟨357, true, (51227/500000)⟩, ⟨47, true, (38897/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 52, [92, 13, 67], ⟨18, true, (4708/15625)⟩⟩, ⟨.polynomial 27, [91, 90, 11], ⟨79, true, (35803/125000)⟩⟩, ⟨.polynomial 28, [19, 85, 78], ⟨123, true, (18261/50000)⟩⟩, ⟨.polynomial 30, [87, 11, 74], ⟨256, true, (34577/100000)⟩⟩, ⟨.polynomial 31, [87, 12, 72], ⟨127, true, (34577/100000)⟩⟩, ⟨.polynomial 32, [88, 27, 72], ⟨128, true, (10947/31250)⟩⟩, ⟨.polynomial 33, [12, 35, 77], ⟨356, true, (74389/200000)⟩⟩, ⟨.polynomial 53, [55, 77, 23], ⟨158, true, (35749/100000)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (35749/100000)⟩, ⟨356, true, (74389/200000)⟩, ⟨128, true, (10947/31250)⟩, ⟨127, true, (34577/100000)⟩, ⟨256, true, (34577/100000)⟩, ⟨123, true, (18261/50000)⟩, ⟨79, true, (35803/125000)⟩, ⟨18, true, (4708/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨158, true, (35749/100000)⟩, ⟨356, true, (74389/200000)⟩, ⟨128, true, (10947/31250)⟩, ⟨127, true, (34577/100000)⟩, ⟨256, true, (34577/100000)⟩, ⟨123, true, (18261/50000)⟩, ⟨79, true, (35803/125000)⟩, ⟨18, true, (4708/15625)⟩, ⟨59, true, (338557/1000000)⟩, ⟨14, true, (353803/1000000)⟩, ⟨45, true, (85397/250000)⟩, ⟨35, true, (532047/1000000)⟩, ⟨29, true, (55867/200000)⟩, ⟨25, true, (77779/200000)⟩, ⟨357, true, (51227/500000)⟩, ⟨267, true, (15977/100000)⟩, ⟨569, true, (152557/1000000)⟩, ⟨258, true, (43287/200000)⟩, ⟨36, true, (139411/1000000)⟩, ⟨137, true, (6613/31250)⟩, ⟨48, true, (61571/500000)⟩, ⟨234, true, (107953/1000000)⟩, ⟨568, true, (161079/500000)⟩, ⟨58, true, (3733/10000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 27, 28, 29, 32, 35, 41, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [40, 16, 66, 71, 13, 12], ⟨26, true, (94161/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [38, 32, 62, 5, 18, 3], ⟨268, true, (42073/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [39, 33, 63, 6, 23, 60, 59], ⟨346, true, (15451/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [40, 34, 64, 7, 67, 55, 28], ⟨468, true, (117383/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [41, 31, 7, 66, 25, 62, 61], ⟨347, true, (151353/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [34, 54, 20, 67, 10, 39, 59], ⟨137, false, (518171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 33, 25, 20, 62, 58, 31], ⟨478, true, (49959/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 34, 58, 60, 79, 18, 35], ⟨37, true, (84247/250000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (84247/250000)⟩, ⟨478, true, (49959/500000)⟩, ⟨137, false, (518171/1000000)⟩, ⟨347, true, (151353/1000000)⟩, ⟨468, true, (117383/1000000)⟩, ⟨346, true, (15451/62500)⟩, ⟨268, true, (42073/250000)⟩, ⟨26, true, (94161/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 35, 59, 61, 28, 31, 15], ⟨78, true, (194507/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 36, 60, 62, 6, 10, 63], ⟨367, true, (89333/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [42, 37, 61, 63, 6, 32, 55], ⟨678, true, (137377/1000000)⟩⟩, ⟨.polynomial 54, [10, 77, 70], ⟨29, true, (280161/1000000)⟩⟩, ⟨.polynomial 60, [4, 82, 26], ⟨35, true, (266221/500000)⟩⟩, ⟨.polynomial 38, [83, 4, 61], ⟨58, true, (380507/1000000)⟩⟩, ⟨.polynomial 39, [75, 12, 59], ⟨128, true, (88573/250000)⟩⟩, ⟨.polynomial 40, [29, 5, 64], ⟨356, true, (9353/25000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (9353/25000)⟩, ⟨128, true, (88573/250000)⟩, ⟨58, true, (380507/1000000)⟩, ⟨35, true, (266221/500000)⟩, ⟨29, true, (280161/1000000)⟩, ⟨678, true, (137377/1000000)⟩, ⟨367, true, (89333/500000)⟩, ⟨78, true, (194507/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [65, 64, 5], ⟨568, true, (323377/1000000)⟩⟩, ⟨.polynomial 55, [30, 83, 5, 88, 57], ⟨26, true, (94277/1000000)⟩⟩, ⟨.polynomial 56, [22, 3, 35, 79, 55], ⟨268, true, (33987/200000)⟩⟩, ⟨.polynomial 0, [24, 75, 84, 76, 52], ⟨234, true, (4351/40000)⟩⟩, ⟨.polynomial 1, [92, 72, 30, 76, 55], ⟨48, true, (3087/25000)⟩⟩, ⟨.polynomial 61, [26, 47, 84, 78, 55], ⟨124, true, (243219/500000)⟩⟩, ⟨.polynomial 5, [0, 76, 83, 79, 61], ⟨146, true, (65401/500000)⟩⟩, ⟨.polynomial 57, [28, 74, 26, 80, 61], ⟨137, true, (106523/500000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (106523/500000)⟩, ⟨146, true, (65401/500000)⟩, ⟨124, true, (243219/500000)⟩, ⟨48, true, (3087/25000)⟩, ⟨234, true, (4351/40000)⟩, ⟨268, true, (33987/200000)⟩, ⟨26, true, (94277/1000000)⟩, ⟨568, true, (323377/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [29, 74, 84, 79, 61], ⟨139, true, (108267/500000)⟩⟩, ⟨.polynomial 8, [30, 96, 79, 38, 86, 12, 66], ⟨236, true, (18129/100000)⟩⟩, ⟨.polynomial 46, [77, 12, 19, 56, 51, 96, 68], ⟨178, true, (123701/1000000)⟩⟩, ⟨.polynomial 47, [84, 94, 78, 45, 22, 96, 21], ⟨46, true, (65741/500000)⟩⟩, ⟨.polynomial 48, [15, 89, 12, 101, 99, 33, 65], ⟨36, true, (35229/250000)⟩⟩, ⟨.polynomial 49, [100, 14, 12, 102, 15, 90, 66], ⟨68, true, (1832/15625)⟩⟩, ⟨.polynomial 12, [93, 86, 30, 10, 15, 88, 54], ⟨258, true, (6843/31250)⟩⟩, ⟨.polynomial 14, [102, 6, 97, 86, 39, 85, 74], ⟨569, true, (30571/200000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (30571/200000)⟩, ⟨258, true, (6843/31250)⟩, ⟨68, true, (1832/15625)⟩, ⟨36, true, (35229/250000)⟩, ⟨46, true, (65741/500000)⟩, ⟨178, true, (123701/1000000)⟩, ⟨236, true, (18129/100000)⟩, ⟨139, true, (108267/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [99, 7, 38, 86, 98, 8, 75], ⟨679, true, (100893/1000000)⟩⟩, ⟨.polynomial 16, [46, 84, 95, 42, 103, 11, 65], ⟨27, true, (20479/100000)⟩⟩, ⟨.polynomial 17, [38, 85, 83, 12, 96, 11, 66], ⟨267, true, (3209/20000)⟩⟩, ⟨.polynomial 50, [22, 86, 65, 30, 63, 88, 69], ⟨47, true, (78209/500000)⟩⟩, ⟨.polynomial 51, [16, 63, 93, 98, 41, 89, 74], ⟨357, true, (51617/500000)⟩⟩, ⟨.polynomial 21, [3, 107, 99], ⟨25, true, (39079/100000)⟩⟩, ⟨.polynomial 58, [20, 104, 97], ⟨29, true, (280277/1000000)⟩⟩, ⟨.polynomial 59, [31, 109, 2], ⟨35, true, (266611/500000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (266611/500000)⟩, ⟨29, true, (280277/1000000)⟩, ⟨25, true, (39079/100000)⟩, ⟨357, true, (51617/500000)⟩, ⟨47, true, (78209/500000)⟩, ⟨267, true, (3209/20000)⟩, ⟨27, true, (20479/100000)⟩, ⟨679, true, (100893/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨35, true, (266611/500000)⟩, ⟨29, true, (280277/1000000)⟩, ⟨25, true, (39079/100000)⟩, ⟨357, true, (51617/500000)⟩, ⟨47, true, (78209/500000)⟩, ⟨267, true, (3209/20000)⟩, ⟨679, true, (100893/1000000)⟩, ⟨569, true, (30571/200000)⟩, ⟨258, true, (6843/31250)⟩, ⟨68, true, (1832/15625)⟩, ⟨36, true, (35229/250000)⟩, ⟨46, true, (65741/500000)⟩, ⟨178, true, (123701/1000000)⟩, ⟨236, true, (18129/100000)⟩, ⟨137, true, (106523/500000)⟩, ⟨146, true, (65401/500000)⟩, ⟨48, true, (3087/25000)⟩, ⟨234, true, (4351/40000)⟩, ⟨268, true, (33987/200000)⟩, ⟨568, true, (323377/1000000)⟩, ⟨58, true, (380507/1000000)⟩, ⟨367, true, (89333/500000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 26, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [4, 68, 51], ⟨45, true, (171209/500000)⟩⟩, ⟨.polynomial 23, [12, 68, 16], ⟨14, true, (88821/250000)⟩⟩, ⟨.polynomial 25, [71, 66, 9], ⟨59, true, (67771/200000)⟩⟩, ⟨.polynomial 52, [70, 12, 46], ⟨18, true, (18953/62500)⟩⟩, ⟨.polynomial 27, [69, 68, 10], ⟨79, true, (286893/1000000)⟩⟩, ⟨.polynomial 28, [18, 64, 57], ⟨123, true, (36729/100000)⟩⟩, ⟨.polynomial 30, [66, 11, 53], ⟨256, true, (6929/20000)⟩⟩, ⟨.polynomial 31, [66, 12, 51], ⟨127, true, (6929/20000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (6929/20000)⟩, ⟨256, true, (6929/20000)⟩, ⟨123, true, (36729/100000)⟩, ⟨79, true, (286893/1000000)⟩, ⟨18, true, (18953/62500)⟩, ⟨59, true, (67771/200000)⟩, ⟨14, true, (88821/250000)⟩, ⟨45, true, (171209/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [67, 26, 51], ⟨128, true, (71187/200000)⟩⟩, ⟨.polynomial 33, [12, 30, 56], ⟨356, true, (3749/10000)⟩⟩, ⟨.polynomial 53, [35, 56, 22], ⟨158, true, (7171/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [49, 18, 75, 80, 13, 12], ⟨26, true, (591/6250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [47, 41, 71, 5, 20, 3], ⟨268, true, (85591/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 42, 72, 6, 30, 69, 68], ⟨346, true, (123939/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [49, 43, 73, 7, 76, 64, 37], ⟨468, true, (117431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 40, 7, 75, 32, 71, 70], ⟨347, true, (151757/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (151757/1000000)⟩, ⟨468, true, (117431/1000000)⟩, ⟨346, true, (123939/500000)⟩, ⟨268, true, (85591/500000)⟩, ⟨26, true, (591/6250)⟩, ⟨158, true, (7171/20000)⟩, ⟨356, true, (3749/10000)⟩, ⟨128, true, (71187/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [43, 63, 21, 76, 10, 48, 68], ⟨137, false, (103567/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 42, 31, 20, 71, 67, 40], ⟨478, true, (99971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 43, 67, 69, 88, 18, 44], ⟨37, true, (10537/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 44, 68, 70, 35, 39, 15], ⟨78, true, (39251/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 45, 69, 71, 6, 10, 72], ⟨367, true, (179327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 46, 70, 72, 6, 40, 64], ⟨678, true, (17199/125000)⟩⟩, ⟨.polynomial 54, [10, 86, 79], ⟨29, true, (3507/12500)⟩⟩, ⟨.polynomial 60, [4, 91, 26], ⟨35, true, (266709/500000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (266709/500000)⟩, ⟨29, true, (3507/12500)⟩, ⟨678, true, (17199/125000)⟩, ⟨367, true, (179327/1000000)⟩, ⟨78, true, (39251/200000)⟩, ⟨37, true, (10537/31250)⟩, ⟨478, true, (99971/1000000)⟩, ⟨137, false, (103567/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [92, 4, 70], ⟨58, true, (76451/200000)⟩⟩, ⟨.polynomial 39, [84, 12, 68], ⟨128, true, (178591/500000)⟩⟩, ⟨.polynomial 40, [29, 5, 73], ⟨356, true, (375561/1000000)⟩⟩, ⟨.polynomial 43, [74, 73, 5], ⟨568, true, (40449/125000)⟩⟩, ⟨.polynomial 55, [30, 92, 5, 97, 66], ⟨26, true, (473/5000)⟩⟩, ⟨.polynomial 56, [22, 3, 37, 88, 64], ⟨268, true, (171697/1000000)⟩⟩, ⟨.polynomial 0, [24, 84, 93, 85, 61], ⟨234, true, (54527/500000)⟩⟩, ⟨.polynomial 1, [101, 81, 30, 85, 64], ⟨48, true, (30911/250000)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (30911/250000)⟩, ⟨234, true, (54527/500000)⟩, ⟨268, true, (171697/1000000)⟩, ⟨26, true, (473/5000)⟩, ⟨568, true, (40449/125000)⟩, ⟨356, true, (375561/1000000)⟩, ⟨128, true, (178591/500000)⟩, ⟨58, true, (76451/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [26, 56, 93, 87, 64], ⟨124, true, (487213/1000000)⟩⟩, ⟨.polynomial 5, [0, 85, 92, 88, 70], ⟨146, true, (130911/1000000)⟩⟩, ⟨.polynomial 57, [28, 83, 26, 89, 70], ⟨137, true, (26701/125000)⟩⟩, ⟨.polynomial 7, [29, 83, 93, 88, 70], ⟨139, true, (216763/1000000)⟩⟩, ⟨.polynomial 8, [30, 105, 88, 38, 95, 12, 75], ⟨236, true, (90993/500000)⟩⟩, ⟨.polynomial 46, [86, 12, 19, 65, 60, 105, 77], ⟨178, true, (30991/250000)⟩⟩, ⟨.polynomial 47, [93, 103, 87, 48, 22, 105, 21], ⟨46, true, (13191/100000)⟩⟩, ⟨.polynomial 48, [15, 98, 12, 110, 108, 33, 74], ⟨36, true, (70707/500000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (70707/500000)⟩, ⟨46, true, (13191/100000)⟩, ⟨178, true, (30991/250000)⟩, ⟨236, true, (90993/500000)⟩, ⟨139, true, (216763/1000000)⟩, ⟨137, true, (26701/125000)⟩, ⟨146, true, (130911/1000000)⟩, ⟨124, true, (487213/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨36, true, (70707/500000)⟩, ⟨46, true, (13191/100000)⟩, ⟨178, true, (30991/250000)⟩, ⟨236, true, (90993/500000)⟩, ⟨139, true, (216763/1000000)⟩, ⟨137, true, (26701/125000)⟩, ⟨146, true, (130911/1000000)⟩, ⟨124, true, (487213/1000000)⟩, ⟨48, true, (30911/250000)⟩, ⟨234, true, (54527/500000)⟩, ⟨268, true, (171697/1000000)⟩, ⟨26, true, (473/5000)⟩, ⟨568, true, (40449/125000)⟩, ⟨128, true, (178591/500000)⟩, ⟨58, true, (76451/200000)⟩, ⟨35, true, (266709/500000)⟩, ⟨367, true, (179327/1000000)⟩, ⟨37, true, (10537/31250)⟩, ⟨347, true, (151757/1000000)⟩, ⟨158, true, (7171/20000)⟩, ⟨256, true, (6929/20000)⟩, ⟨123, true, (36729/100000)⟩, ⟨79, true, (286893/1000000)⟩, ⟨59, true, (67771/200000)⟩, ⟨14, true, (88821/250000)⟩, ⟨25, true, (39079/100000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 24, 29, 33, 34, 35, 37, 38, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [73, 13, 12, 75, 14, 63, 39], ⟨68, true, (58893/500000)⟩⟩, ⟨.polynomial 12, [66, 59, 20, 10, 14, 61, 27], ⟨258, true, (219827/1000000)⟩⟩, ⟨.polynomial 14, [75, 6, 70, 59, 25, 58, 47], ⟨569, true, (152929/1000000)⟩⟩, ⟨.polynomial 15, [72, 7, 25, 59, 71, 8, 48], ⟨679, true, (10107/100000)⟩⟩, ⟨.polynomial 16, [29, 57, 68, 28, 76, 11, 38], ⟨27, true, (205481/1000000)⟩⟩, ⟨.polynomial 17, [25, 58, 56, 12, 69, 11, 39], ⟨267, true, (16071/100000)⟩⟩, ⟨.polynomial 50, [21, 59, 38, 24, 36, 61, 42], ⟨47, true, (156687/1000000)⟩⟩, ⟨.polynomial 51, [16, 36, 66, 71, 28, 62, 47], ⟨357, true, (103499/1000000)⟩⟩]
def state27 : List Endpoint := [⟨357, true, (103499/1000000)⟩, ⟨47, true, (156687/1000000)⟩, ⟨267, true, (16071/100000)⟩, ⟨27, true, (205481/1000000)⟩, ⟨679, true, (10107/100000)⟩, ⟨569, true, (152929/1000000)⟩, ⟨258, true, (219827/1000000)⟩, ⟨68, true, (58893/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [3, 80, 72], ⟨25, true, (391481/1000000)⟩⟩, ⟨.polynomial 58, [20, 77, 70], ⟨29, true, (1403/5000)⟩⟩, ⟨.polynomial 59, [27, 82, 2], ⟨35, true, (533683/1000000)⟩⟩, ⟨.polynomial 22, [4, 83, 66], ⟨45, true, (342687/1000000)⟩⟩, ⟨.polynomial 23, [13, 83, 18], ⟨14, true, (355821/1000000)⟩⟩, ⟨.polynomial 25, [86, 81, 10], ⟨59, true, (338929/1000000)⟩⟩, ⟨.polynomial 52, [85, 13, 61], ⟨18, true, (151893/500000)⟩⟩, ⟨.polynomial 27, [84, 83, 11], ⟨79, true, (28707/100000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (28707/100000)⟩, ⟨18, true, (151893/500000)⟩, ⟨59, true, (338929/1000000)⟩, ⟨14, true, (355821/1000000)⟩, ⟨45, true, (342687/1000000)⟩, ⟨35, true, (533683/1000000)⟩, ⟨29, true, (1403/5000)⟩, ⟨25, true, (391481/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [19, 79, 72], ⟨123, true, (183993/500000)⟩⟩, ⟨.polynomial 30, [81, 11, 68], ⟨256, true, (34671/100000)⟩⟩, ⟨.polynomial 31, [81, 12, 66], ⟨127, true, (34671/100000)⟩⟩, ⟨.polynomial 32, [82, 29, 66], ⟨128, true, (357697/1000000)⟩⟩, ⟨.polynomial 33, [12, 36, 71], ⟨356, true, (187913/500000)⟩⟩, ⟨.polynomial 53, [50, 71, 23], ⟨158, true, (358813/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [64, 19, 90, 95, 13, 12], ⟨26, true, (94703/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [62, 56, 86, 5, 21, 3], ⟨268, true, (86057/500000)⟩⟩]
def state29 : List Endpoint := [⟨268, true, (86057/500000)⟩, ⟨26, true, (94703/1000000)⟩, ⟨158, true, (358813/1000000)⟩, ⟨356, true, (187913/500000)⟩, ⟨128, true, (357697/1000000)⟩, ⟨127, true, (34671/100000)⟩, ⟨256, true, (34671/100000)⟩, ⟨123, true, (183993/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [63, 57, 87, 6, 33, 84, 83], ⟨346, true, (124057/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [64, 58, 88, 7, 91, 79, 52], ⟨468, true, (117449/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 55, 7, 90, 35, 86, 85], ⟨347, true, (30379/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [58, 78, 21, 91, 10, 63, 83], ⟨137, false, (517723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 57, 33, 20, 86, 82, 55], ⟨478, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 58, 82, 84, 103, 18, 59], ⟨37, true, (337261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 59, 83, 85, 38, 44, 15], ⟨78, true, (98373/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 60, 84, 86, 6, 10, 87], ⟨367, true, (179541/1000000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (179541/1000000)⟩, ⟨78, true, (98373/500000)⟩, ⟨37, true, (337261/1000000)⟩, ⟨478, true, (99989/1000000)⟩, ⟨137, false, (517723/1000000)⟩, ⟨347, true, (30379/200000)⟩, ⟨468, true, (117449/1000000)⟩, ⟨346, true, (124057/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨367, true, (179541/1000000)⟩, ⟨78, true, (98373/500000)⟩, ⟨37, true, (337261/1000000)⟩, ⟨478, true, (99989/1000000)⟩, ⟨137, false, (517723/1000000)⟩, ⟨347, true, (30379/200000)⟩, ⟨468, true, (117449/1000000)⟩, ⟨268, true, (86057/500000)⟩, ⟨26, true, (94703/1000000)⟩, ⟨158, true, (358813/1000000)⟩, ⟨127, true, (34671/100000)⟩, ⟨256, true, (34671/100000)⟩, ⟨123, true, (183993/500000)⟩, ⟨79, true, (28707/100000)⟩, ⟨59, true, (338929/1000000)⟩, ⟨14, true, (355821/1000000)⟩, ⟨45, true, (342687/1000000)⟩, ⟨25, true, (391481/1000000)⟩, ⟨357, true, (103499/1000000)⟩, ⟨258, true, (219827/1000000)⟩, ⟨36, true, (70707/500000)⟩, ⟨568, true, (40449/125000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 23, 24, 30, 32, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [30, 25, 49, 51, 6, 21, 43], ⟨678, true, (4301/31250)⟩⟩, ⟨.polynomial 54, [9, 65, 58], ⟨29, true, (280703/1000000)⟩⟩, ⟨.polynomial 60, [4, 70, 20], ⟨35, true, (1668/3125)⟩⟩, ⟨.polynomial 38, [71, 4, 49], ⟨58, true, (191373/500000)⟩⟩, ⟨.polynomial 39, [63, 11, 47], ⟨128, true, (179057/500000)⟩⟩, ⟨.polynomial 40, [23, 5, 52], ⟨356, true, (9401/25000)⟩⟩, ⟨.polynomial 43, [53, 52, 5], ⟨568, true, (20227/62500)⟩⟩, ⟨.polynomial 55, [24, 71, 5, 76, 45], ⟨26, true, (47359/500000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (47359/500000)⟩, ⟨568, true, (20227/62500)⟩, ⟨356, true, (9401/25000)⟩, ⟨128, true, (179057/500000)⟩, ⟨58, true, (191373/500000)⟩, ⟨35, true, (1668/3125)⟩, ⟨29, true, (280703/1000000)⟩, ⟨678, true, (4301/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [19, 3, 27, 67, 43], ⟨268, true, (172287/1000000)⟩⟩, ⟨.polynomial 0, [21, 63, 72, 64, 40], ⟨234, true, (109147/1000000)⟩⟩, ⟨.polynomial 1, [80, 60, 26, 64, 43], ⟨48, true, (123697/1000000)⟩⟩, ⟨.polynomial 61, [23, 35, 72, 66, 43], ⟨124, true, (487473/1000000)⟩⟩, ⟨.polynomial 5, [0, 64, 71, 67, 49], ⟨146, true, (32737/250000)⟩⟩, ⟨.polynomial 57, [25, 62, 23, 68, 49], ⟨137, true, (213813/1000000)⟩⟩, ⟨.polynomial 7, [26, 62, 72, 67, 49], ⟨139, true, (5421/25000)⟩⟩, ⟨.polynomial 8, [27, 84, 67, 32, 74, 12, 54], ⟨236, true, (18223/100000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (18223/100000)⟩, ⟨139, true, (5421/25000)⟩, ⟨137, true, (213813/1000000)⟩, ⟨146, true, (32737/250000)⟩, ⟨124, true, (487473/1000000)⟩, ⟨48, true, (123697/1000000)⟩, ⟨234, true, (109147/1000000)⟩, ⟨268, true, (172287/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [65, 12, 19, 44, 39, 84, 56], ⟨178, true, (3101/25000)⟩⟩, ⟨.polynomial 47, [72, 82, 66, 37, 22, 84, 21], ⟨46, true, (132053/1000000)⟩⟩, ⟨.polynomial 48, [15, 77, 12, 89, 87, 30, 53], ⟨36, true, (70791/500000)⟩⟩, ⟨.polynomial 49, [88, 14, 12, 90, 15, 78, 54], ⟨68, true, (29487/250000)⟩⟩, ⟨.polynomial 12, [81, 74, 29, 10, 15, 76, 42], ⟨258, true, (220091/1000000)⟩⟩, ⟨.polynomial 14, [90, 6, 85, 74, 35, 73, 62], ⟨569, true, (3059/20000)⟩⟩, ⟨.polynomial 15, [87, 7, 35, 74, 86, 8, 63], ⟨679, true, (20227/200000)⟩⟩, ⟨.polynomial 16, [40, 72, 83, 38, 91, 11, 53], ⟨27, true, (205729/1000000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (205729/1000000)⟩, ⟨679, true, (20227/200000)⟩, ⟨569, true, (3059/20000)⟩, ⟨258, true, (220091/1000000)⟩, ⟨68, true, (29487/250000)⟩, ⟨36, true, (70791/500000)⟩, ⟨46, true, (132053/1000000)⟩, ⟨178, true, (3101/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [35, 73, 71, 12, 84, 11, 54], ⟨267, true, (160803/1000000)⟩⟩, ⟨.polynomial 50, [22, 74, 53, 30, 51, 76, 57], ⟨47, true, (7839/50000)⟩⟩, ⟨.polynomial 51, [16, 51, 81, 86, 38, 77, 62], ⟨357, true, (25897/250000)⟩⟩, ⟨.polynomial 21, [3, 95, 87], ⟨25, true, (391729/1000000)⟩⟩, ⟨.polynomial 58, [20, 92, 85], ⟨29, true, (140359/500000)⟩⟩, ⟨.polynomial 59, [31, 97, 2], ⟨35, true, (533849/1000000)⟩⟩, ⟨.polynomial 22, [4, 98, 81], ⟨45, true, (17139/50000)⟩⟩, ⟨.polynomial 23, [13, 98, 18], ⟨14, true, (356001/1000000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (356001/1000000)⟩, ⟨45, true, (17139/50000)⟩, ⟨35, true, (533849/1000000)⟩, ⟨29, true, (140359/500000)⟩, ⟨25, true, (391729/1000000)⟩, ⟨357, true, (25897/250000)⟩, ⟨47, true, (7839/50000)⟩, ⟨267, true, (160803/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨14, true, (356001/1000000)⟩, ⟨45, true, (17139/50000)⟩, ⟨35, true, (533849/1000000)⟩, ⟨29, true, (140359/500000)⟩, ⟨25, true, (391729/1000000)⟩, ⟨357, true, (25897/250000)⟩, ⟨267, true, (160803/1000000)⟩, ⟨679, true, (20227/200000)⟩, ⟨569, true, (3059/20000)⟩, ⟨258, true, (220091/1000000)⟩, ⟨68, true, (29487/250000)⟩, ⟨36, true, (70791/500000)⟩, ⟨178, true, (3101/25000)⟩, ⟨236, true, (18223/100000)⟩, ⟨137, true, (213813/1000000)⟩, ⟨48, true, (123697/1000000)⟩, ⟨234, true, (109147/1000000)⟩, ⟨268, true, (172287/1000000)⟩, ⟨568, true, (20227/62500)⟩, ⟨58, true, (191373/500000)⟩, ⟨367, true, (179541/1000000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 23, 25, 28, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [68, 63, 8], ⟨59, true, (6779/20000)⟩⟩, ⟨.polynomial 52, [67, 11, 43], ⟨18, true, (75987/250000)⟩⟩, ⟨.polynomial 27, [66, 65, 9], ⟨79, true, (57427/200000)⟩⟩, ⟨.polynomial 28, [16, 61, 54], ⟨123, true, (36823/100000)⟩⟩, ⟨.polynomial 30, [63, 10, 50], ⟨256, true, (346803/1000000)⟩⟩, ⟨.polynomial 31, [63, 11, 48], ⟨127, true, (346803/1000000)⟩⟩, ⟨.polynomial 32, [64, 23, 48], ⟨128, true, (358287/1000000)⟩⟩, ⟨.polynomial 33, [12, 27, 53], ⟨356, true, (376129/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (376129/1000000)⟩, ⟨128, true, (358287/1000000)⟩, ⟨127, true, (346803/1000000)⟩, ⟨256, true, (346803/1000000)⟩, ⟨123, true, (36823/100000)⟩, ⟨79, true, (57427/200000)⟩, ⟨18, true, (75987/250000)⟩, ⟨59, true, (6779/20000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [32, 53, 20], ⟨158, true, (358889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [46, 17, 72, 77, 13, 12], ⟨26, true, (18951/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [44, 38, 68, 5, 19, 3], ⟨268, true, (172427/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [45, 39, 69, 6, 27, 66, 65], ⟨346, true, (49639/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [46, 40, 70, 7, 73, 61, 34], ⟨468, true, (7341/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 37, 7, 72, 29, 68, 67], ⟨347, true, (151941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [40, 60, 20, 73, 10, 45, 65], ⟨137, false, (517683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 39, 29, 20, 68, 64, 37], ⟨478, true, (19999/200000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (19999/200000)⟩, ⟨137, false, (517683/1000000)⟩, ⟨347, true, (151941/1000000)⟩, ⟨468, true, (7341/62500)⟩, ⟨346, true, (49639/200000)⟩, ⟨268, true, (172427/1000000)⟩, ⟨26, true, (18951/200000)⟩, ⟨158, true, (358889/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 40, 64, 66, 85, 18, 41], ⟨37, true, (337289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 41, 65, 67, 32, 36, 15], ⟨78, true, (19689/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [47, 42, 66, 68, 6, 10, 69], ⟨367, true, (44903/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [48, 43, 67, 69, 6, 37, 61], ⟨678, true, (137641/1000000)⟩⟩, ⟨.polynomial 54, [10, 83, 76], ⟨29, true, (56151/200000)⟩⟩, ⟨.polynomial 60, [4, 88, 26], ⟨35, true, (533877/1000000)⟩⟩, ⟨.polynomial 38, [89, 4, 67], ⟨58, true, (38289/100000)⟩⟩, ⟨.polynomial 39, [81, 12, 65], ⟨128, true, (358427/1000000)⟩⟩]
def state37 : List Endpoint := [⟨128, true, (358427/1000000)⟩, ⟨58, true, (38289/100000)⟩, ⟨35, true, (533877/1000000)⟩, ⟨29, true, (56151/200000)⟩, ⟨678, true, (137641/1000000)⟩, ⟨367, true, (44903/250000)⟩, ⟨78, true, (19689/100000)⟩, ⟨37, true, (337289/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 40, [29, 5, 70], ⟨356, true, (1881/5000)⟩⟩, ⟨.polynomial 43, [71, 70, 5], ⟨568, true, (323641/1000000)⟩⟩, ⟨.polynomial 55, [30, 89, 5, 94, 63], ⟨26, true, (2369/25000)⟩⟩, ⟨.polynomial 56, [22, 3, 36, 85, 61], ⟨268, true, (34497/200000)⟩⟩, ⟨.polynomial 0, [24, 81, 90, 82, 58], ⟨234, true, (5459/50000)⟩⟩, ⟨.polynomial 1, [98, 78, 30, 82, 61], ⟨48, true, (30929/250000)⟩⟩, ⟨.polynomial 61, [26, 53, 90, 84, 61], ⟨124, true, (121891/250000)⟩⟩, ⟨.polynomial 5, [0, 82, 89, 85, 67], ⟨146, true, (1637/12500)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (1637/12500)⟩, ⟨124, true, (121891/250000)⟩, ⟨48, true, (30929/250000)⟩, ⟨234, true, (5459/50000)⟩, ⟨268, true, (34497/200000)⟩, ⟨26, true, (2369/25000)⟩, ⟨568, true, (323641/1000000)⟩, ⟨356, true, (1881/5000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [28, 80, 26, 86, 67], ⟨137, true, (106943/500000)⟩⟩, ⟨.polynomial 7, [29, 80, 90, 85, 67], ⟨139, true, (216867/1000000)⟩⟩, ⟨.polynomial 8, [30, 102, 85, 38, 92, 12, 72], ⟨236, true, (45579/250000)⟩⟩, ⟨.polynomial 46, [83, 12, 19, 62, 57, 102, 74], ⟨178, true, (62031/500000)⟩⟩, ⟨.polynomial 47, [90, 100, 84, 47, 22, 102, 21], ⟨46, true, (66051/500000)⟩⟩, ⟨.polynomial 48, [15, 95, 12, 107, 105, 33, 71], ⟨36, true, (141639/1000000)⟩⟩, ⟨.polynomial 49, [106, 14, 12, 108, 15, 96, 72], ⟨68, true, (59/500)⟩⟩, ⟨.polynomial 12, [99, 92, 30, 10, 15, 94, 60], ⟨258, true, (110089/500000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (110089/500000)⟩, ⟨68, true, (59/500)⟩, ⟨36, true, (141639/1000000)⟩, ⟨46, true, (66051/500000)⟩, ⟨178, true, (62031/500000)⟩, ⟨236, true, (45579/250000)⟩, ⟨139, true, (216867/1000000)⟩, ⟨137, true, (106943/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨258, true, (110089/500000)⟩, ⟨68, true, (59/500)⟩, ⟨36, true, (141639/1000000)⟩, ⟨46, true, (66051/500000)⟩, ⟨178, true, (62031/500000)⟩, ⟨236, true, (45579/250000)⟩, ⟨139, true, (216867/1000000)⟩, ⟨137, true, (106943/500000)⟩, ⟨146, true, (1637/12500)⟩, ⟨124, true, (121891/250000)⟩, ⟨48, true, (30929/250000)⟩, ⟨234, true, (5459/50000)⟩, ⟨268, true, (34497/200000)⟩, ⟨26, true, (2369/25000)⟩, ⟨58, true, (38289/100000)⟩, ⟨37, true, (337289/1000000)⟩, ⟨256, true, (346803/1000000)⟩, ⟨123, true, (36823/100000)⟩, ⟨79, true, (57427/200000)⟩, ⟨59, true, (6779/20000)⟩, ⟨14, true, (356001/1000000)⟩, ⟨25, true, (391729/1000000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 23, 35, 36, 37, 39, 40, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 14, [67, 6, 62, 52, 19, 51, 40], ⟨569, true, (152957/1000000)⟩⟩, ⟨.polynomial 15, [64, 7, 19, 52, 63, 8, 41], ⟨679, true, (50579/500000)⟩⟩, ⟨.polynomial 16, [23, 50, 61, 22, 68, 11, 32], ⟨27, true, (25727/125000)⟩⟩, ⟨.polynomial 17, [19, 51, 49, 12, 62, 11, 33], ⟨267, true, (40209/250000)⟩⟩, ⟨.polynomial 51, [15, 29, 58, 63, 21, 54, 39], ⟨357, true, (103619/1000000)⟩⟩, ⟨.polynomial 21, [2, 71, 64], ⟨25, true, (48977/125000)⟩⟩, ⟨.polynomial 58, [19, 68, 62], ⟨29, true, (7019/25000)⟩⟩, ⟨.polynomial 59, [22, 73, 2], ⟨35, true, (133477/250000)⟩⟩]
def state40 : List Endpoint := [⟨35, true, (133477/250000)⟩, ⟨29, true, (7019/25000)⟩, ⟨25, true, (48977/125000)⟩, ⟨357, true, (103619/1000000)⟩, ⟨267, true, (40209/250000)⟩, ⟨27, true, (25727/125000)⟩, ⟨679, true, (50579/500000)⟩, ⟨569, true, (152957/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [11, 73, 16], ⟨14, true, (178031/500000)⟩⟩, ⟨.polynomial 25, [76, 71, 8], ⟨59, true, (338957/1000000)⟩⟩, ⟨.polynomial 52, [75, 11, 52], ⟨18, true, (38/125)⟩⟩, ⟨.polynomial 27, [74, 73, 9], ⟨79, true, (143579/500000)⟩⟩, ⟨.polynomial 28, [17, 70, 63], ⟨123, true, (92079/250000)⟩⟩, ⟨.polynomial 30, [72, 9, 59], ⟨256, true, (86709/250000)⟩⟩, ⟨.polynomial 31, [72, 10, 57], ⟨127, true, (86709/250000)⟩⟩, ⟨.polynomial 32, [73, 27, 57], ⟨128, true, (71697/200000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (71697/200000)⟩, ⟨127, true, (86709/250000)⟩, ⟨256, true, (86709/250000)⟩, ⟨123, true, (92079/250000)⟩, ⟨79, true, (143579/500000)⟩, ⟨18, true, (38/125)⟩, ⟨59, true, (338957/1000000)⟩, ⟨14, true, (178031/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [41, 61, 20], ⟨158, true, (358911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [54, 16, 79, 84, 11, 10], ⟨26, true, (94773/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [52, 47, 76, 4, 18, 2], ⟨268, true, (172533/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 44, 4, 78, 30, 74, 73], ⟨347, true, (151957/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,1, false⟩, [47, 66, 16, 79, 7, 52, 71], ⟨137, false, (517669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 46, 28, 16, 74, 70, 44], ⟨478, true, (99997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 47, 70, 72, 90, 14, 48], ⟨37, true, (337299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 48, 71, 73, 33, 37, 12], ⟨78, true, (39387/200000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (39387/200000)⟩, ⟨37, true, (337299/1000000)⟩, ⟨478, true, (99997/1000000)⟩, ⟨137, false, (517669/1000000)⟩, ⟨347, true, (151957/1000000)⟩, ⟨268, true, (172533/1000000)⟩, ⟨26, true, (94773/1000000)⟩, ⟨158, true, (358911/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [6, 86, 80], ⟨29, true, (280773/1000000)⟩⟩, ⟨.polynomial 60, [2, 91, 20], ⟨35, true, (266959/500000)⟩⟩, ⟨.polynomial 38, [92, 2, 71], ⟨58, true, (76587/200000)⟩⟩, ⟨.polynomial 39, [85, 8, 69], ⟨128, true, (358533/1000000)⟩⟩, ⟨.polynomial 55, [22, 90, 3, 95, 65], ⟨26, true, (3791/40000)⟩⟩, ⟨.polynomial 56, [15, 1, 29, 87, 63], ⟨268, true, (21569/125000)⟩⟩, ⟨.polynomial 0, [17, 83, 91, 84, 61], ⟨234, true, (13649/125000)⟩⟩, ⟨.polynomial 61, [18, 55, 91, 85, 63], ⟨124, true, (121899/250000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (121899/250000)⟩, ⟨234, true, (13649/125000)⟩, ⟨268, true, (21569/125000)⟩, ⟨26, true, (3791/40000)⟩, ⟨128, true, (358533/1000000)⟩, ⟨58, true, (76587/200000)⟩, ⟨35, true, (266959/500000)⟩, ⟨29, true, (280773/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨124, true, (121899/250000)⟩, ⟨234, true, (13649/125000)⟩, ⟨268, true, (21569/125000)⟩, ⟨26, true, (3791/40000)⟩, ⟨128, true, (358533/1000000)⟩, ⟨58, true, (76587/200000)⟩, ⟨35, true, (266959/500000)⟩, ⟨37, true, (337299/1000000)⟩, ⟨478, true, (99997/1000000)⟩, ⟨137, false, (517669/1000000)⟩, ⟨347, true, (151957/1000000)⟩, ⟨158, true, (358911/1000000)⟩, ⟨127, true, (86709/250000)⟩, ⟨256, true, (86709/250000)⟩, ⟨123, true, (92079/250000)⟩, ⟨79, true, (143579/500000)⟩, ⟨59, true, (338957/1000000)⟩, ⟨14, true, (178031/500000)⟩, ⟨25, true, (48977/125000)⟩, ⟨36, true, (141639/1000000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨148, true, (152189/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 17, 18, 19, 20, 22, 23, 26, 34, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 5, [0, 48, 55, 51, 33], ⟨146, true, (26193/200000)⟩⟩, ⟨.polynomial 57, [15, 46, 13, 52, 33], ⟨137, true, (26739/125000)⟩⟩, ⟨.polynomial 7, [16, 46, 56, 51, 33], ⟨139, true, (216877/1000000)⟩⟩, ⟨.polynomial 8, [17, 67, 51, 21, 58, 9, 38], ⟨236, true, (91173/500000)⟩⟩, ⟨.polynomial 46, [49, 9, 12, 29, 25, 67, 40], ⟨178, true, (12407/100000)⟩⟩, ⟨.polynomial 47, [56, 65, 50, 24, 15, 67, 14], ⟨46, true, (66059/500000)⟩⟩, ⟨.polynomial 12, [63, 56, 17, 7, 10, 58, 26], ⟨258, true, (13763/62500)⟩⟩, ⟨.polynomial 14, [71, 4, 66, 56, 23, 55, 44], ⟨569, true, (152959/1000000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (152959/1000000)⟩, ⟨258, true, (13763/62500)⟩, ⟨46, true, (66059/500000)⟩, ⟨178, true, (12407/100000)⟩, ⟨236, true, (91173/500000)⟩, ⟨139, true, (216877/1000000)⟩, ⟨137, true, (26739/125000)⟩, ⟨146, true, (26193/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 15, [68, 5, 23, 56, 67, 6, 45], ⟨679, true, (50583/500000)⟩⟩, ⟨.polynomial 16, [27, 54, 65, 26, 72, 9, 36], ⟨27, true, (102923/500000)⟩⟩, ⟨.polynomial 17, [23, 55, 53, 10, 66, 9, 37], ⟨267, true, (160847/1000000)⟩⟩, ⟨.polynomial 51, [12, 34, 62, 67, 25, 58, 43], ⟨357, true, (10363/100000)⟩⟩, ⟨.polynomial 21, [2, 75, 68], ⟨25, true, (195923/500000)⟩⟩, ⟨.polynomial 58, [16, 72, 66], ⟨29, true, (11231/40000)⟩⟩, ⟨.polynomial 59, [21, 77, 2], ⟨35, true, (533929/1000000)⟩⟩, ⟨.polynomial 23, [9, 77, 14], ⟨14, true, (356083/1000000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (356083/1000000)⟩, ⟨35, true, (533929/1000000)⟩, ⟨29, true, (11231/40000)⟩, ⟨25, true, (195923/500000)⟩, ⟨357, true, (10363/100000)⟩, ⟨267, true, (160847/1000000)⟩, ⟨27, true, (102923/500000)⟩, ⟨679, true, (50583/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 25, [80, 75, 8], ⟨59, true, (338959/1000000)⟩⟩, ⟨.polynomial 27, [77, 76, 8], ⟨79, true, (143583/500000)⟩⟩, ⟨.polynomial 28, [14, 73, 66], ⟨123, true, (184173/500000)⟩⟩, ⟨.polynomial 30, [75, 8, 62], ⟨256, true, (346847/1000000)⟩⟩, ⟨.polynomial 31, [75, 9, 60], ⟨127, true, (346847/1000000)⟩⟩, ⟨.polynomial 32, [76, 23, 60], ⟨128, true, (44819/125000)⟩⟩, ⟨.polynomial 53, [45, 64, 17], ⟨158, true, (358919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [57, 15, 82, 87, 10, 9], ⟨26, true, (94779/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (94779/1000000)⟩, ⟨158, true, (358919/1000000)⟩, ⟨128, true, (44819/125000)⟩, ⟨127, true, (346847/1000000)⟩, ⟨256, true, (346847/1000000)⟩, ⟨123, true, (184173/500000)⟩, ⟨79, true, (143583/500000)⟩, ⟨59, true, (338959/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨26, true, (94779/1000000)⟩, ⟨158, true, (358919/1000000)⟩, ⟨128, true, (44819/125000)⟩, ⟨127, true, (346847/1000000)⟩, ⟨256, true, (346847/1000000)⟩, ⟨123, true, (184173/500000)⟩, ⟨79, true, (143583/500000)⟩, ⟨59, true, (338959/1000000)⟩, ⟨14, true, (356083/1000000)⟩, ⟨35, true, (533929/1000000)⟩, ⟨25, true, (195923/500000)⟩, ⟨357, true, (10363/100000)⟩, ⟨258, true, (13763/62500)⟩, ⟨134, false, (672151/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 17, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,8, false⟩, [23, 18, 45, 4, 12, 2], ⟨268, true, (21571/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 16, 36, 38, 56, 10, 17], ⟨37, true, (168651/500000)⟩⟩, ⟨.polynomial 54, [2, 51, 45], ⟨29, true, (280779/1000000)⟩⟩, ⟨.polynomial 60, [1, 56, 14], ⟨35, true, (133483/250000)⟩⟩, ⟨.polynomial 39, [49, 3, 34], ⟨128, true, (44821/125000)⟩⟩, ⟨.polynomial 55, [15, 54, 2, 59, 31], ⟨26, true, (4739/50000)⟩⟩, ⟨.polynomial 0, [11, 46, 54, 47, 26], ⟨234, true, (27299/250000)⟩⟩, ⟨.polynomial 61, [12, 21, 54, 48, 28], ⟨124, true, (60951/125000)⟩⟩]
def state47 : List Endpoint := [⟨124, true, (60951/125000)⟩, ⟨234, true, (27299/250000)⟩, ⟨26, true, (4739/50000)⟩, ⟨128, true, (44821/125000)⟩, ⟨35, true, (133483/250000)⟩, ⟨29, true, (280779/1000000)⟩, ⟨37, true, (168651/500000)⟩, ⟨268, true, (21571/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 5, [0, 46, 53, 49, 33], ⟨146, true, (130967/1000000)⟩⟩, ⟨.polynomial 57, [14, 44, 12, 50, 33], ⟨137, true, (1337/6250)⟩⟩, ⟨.polynomial 7, [15, 44, 54, 49, 33], ⟨139, true, (2711/12500)⟩⟩, ⟨.polynomial 8, [16, 65, 49, 21, 56, 7, 38], ⟨236, true, (45589/250000)⟩⟩, ⟨.polynomial 12, [59, 52, 13, 5, 7, 54, 25], ⟨258, true, (110109/500000)⟩⟩, ⟨.polynomial 14, [67, 2, 62, 52, 20, 51, 41], ⟨569, true, (478/3125)⟩⟩, ⟨.polynomial 15, [64, 3, 20, 52, 63, 4, 42], ⟨679, true, (101169/1000000)⟩⟩, ⟨.polynomial 16, [25, 50, 61, 23, 68, 7, 34], ⟨27, true, (6433/31250)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (6433/31250)⟩, ⟨679, true, (101169/1000000)⟩, ⟨569, true, (478/3125)⟩, ⟨258, true, (110109/500000)⟩, ⟨236, true, (45589/250000)⟩, ⟨139, true, (2711/12500)⟩, ⟨137, true, (1337/6250)⟩, ⟨146, true, (130967/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 17, [20, 51, 49, 8, 62, 7, 35], ⟨267, true, (40213/250000)⟩⟩, ⟨.polynomial 51, [10, 32, 58, 63, 22, 54, 41], ⟨357, true, (51817/500000)⟩⟩, ⟨.polynomial 21, [2, 71, 64], ⟨25, true, (24491/62500)⟩⟩, ⟨.polynomial 58, [13, 68, 62], ⟨29, true, (14039/50000)⟩⟩, ⟨.polynomial 59, [18, 73, 2], ⟨35, true, (33371/62500)⟩⟩, ⟨.polynomial 25, [75, 70, 7], ⟨59, true, (4237/12500)⟩⟩, ⟨.polynomial 27, [72, 71, 7], ⟨79, true, (287169/1000000)⟩⟩, ⟨.polynomial 28, [11, 68, 61], ⟨123, true, (92089/250000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (92089/250000)⟩, ⟨79, true, (287169/1000000)⟩, ⟨59, true, (4237/12500)⟩, ⟨35, true, (33371/62500)⟩, ⟨29, true, (14039/50000)⟩, ⟨25, true, (24491/62500)⟩, ⟨357, true, (51817/500000)⟩, ⟨267, true, (40213/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [70, 7, 57], ⟨256, true, (86713/250000)⟩⟩, ⟨.polynomial 31, [70, 8, 56], ⟨127, true, (86713/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [52, 12, 75, 80, 7, 6], ⟨26, true, (47391/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 42, 1, 73, 20, 69, 68], ⟨347, true, (30393/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 43, 63, 65, 83, 7, 44], ⟨37, true, (337303/1000000)⟩⟩, ⟨.polynomial 54, [2, 78, 72], ⟨29, true, (140391/500000)⟩⟩, ⟨.polynomial 60, [1, 83, 12], ⟨35, true, (533937/1000000)⟩⟩, ⟨.polynomial 62, [7, 18, 79, 78, 53], ⟨235, true, (21693/125000)⟩⟩]
def state50 : List Endpoint := [⟨235, true, (21693/125000)⟩, ⟨35, true, (533937/1000000)⟩, ⟨29, true, (140391/500000)⟩, ⟨37, true, (337303/1000000)⟩, ⟨347, true, (30393/200000)⟩, ⟨26, true, (47391/500000)⟩, ⟨127, true, (86713/250000)⟩, ⟨256, true, (86713/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨235, true, (21693/125000)⟩, ⟨35, true, (533937/1000000)⟩, ⟨29, true, (140391/500000)⟩, ⟨347, true, (30393/200000)⟩, ⟨127, true, (86713/250000)⟩, ⟨256, true, (86713/250000)⟩, ⟨123, true, (92089/250000)⟩, ⟨79, true, (287169/1000000)⟩, ⟨59, true, (4237/12500)⟩, ⟨25, true, (24491/62500)⟩, ⟨146, true, (130967/1000000)⟩, ⟨134, false, (672151/1000000)⟩, ⟨145, true, (327849/1000000)⟩, ⟨157, true, (141849/1000000)⟩, ⟨13, true, (358429/1000000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 6, 7, 8, 9, 10, 13, 23, 45, 46, 47, 48, 49, 51, 53, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 61, [6, 12, 39, 34, 17], ⟨124, true, (487611/1000000)⟩⟩, ⟨.polynomial 57, [7, 29, 5, 35, 20], ⟨137, true, (53481/250000)⟩⟩, ⟨.polynomial 7, [8, 29, 38, 34, 20], ⟨139, true, (216881/1000000)⟩⟩, ⟨.polynomial 8, [9, 49, 34, 12, 40, 4, 24], ⟨236, true, (4559/25000)⟩⟩, ⟨.polynomial 15, [46, 1, 11, 35, 45, 2, 26], ⟨679, true, (10117/100000)⟩⟩, ⟨.polynomial 17, [10, 33, 31, 4, 43, 15, 21], ⟨267, true, (160853/1000000)⟩⟩, ⟨.polynomial 50, [7, 34, 21, 9, 20, 36, 23], ⟨47, true, (156827/1000000)⟩⟩, ⟨.polynomial 63, [7, 35, 46, 10, 13, 37, 24], ⟨247, true, (88911/500000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (88911/500000)⟩, ⟨47, true, (156827/1000000)⟩, ⟨267, true, (160853/1000000)⟩, ⟨679, true, (10117/100000)⟩, ⟨236, true, (4559/25000)⟩, ⟨139, true, (216881/1000000)⟩, ⟨137, true, (53481/250000)⟩, ⟨124, true, (487611/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [1, 53, 38], ⟨45, true, (342827/1000000)⟩⟩, ⟨.polynomial 27, [51, 50, 4], ⟨79, true, (28717/100000)⟩⟩, ⟨.polynomial 28, [6, 47, 41], ⟨123, true, (9209/25000)⟩⟩, ⟨.polynomial 30, [49, 5, 37], ⟨256, true, (346853/1000000)⟩⟩, ⟨.polynomial 31, [49, 6, 36], ⟨127, true, (346853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [33, 44, 50, 9, 5, 16, 41], ⟨467, true, (113261/1000000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (113261/1000000)⟩, ⟨127, true, (346853/1000000)⟩, ⟨256, true, (346853/1000000)⟩, ⟨123, true, (9209/25000)⟩, ⟨79, true, (28717/100000)⟩, ⟨45, true, (342827/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-4237/12500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-9209/25000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((672151/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((672151/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-113261/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-346853/1000000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-28717/100000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (142874209/100000000)
end CoordinateRelation25
def factor25 : Polynomial := [((220/251),[2, 11]), ((13861426459/25100000000),[0, 2]), ((-13861426459/25100000000),[0, 10]), ((-142874209/100000000),[4, 11]), ((142874209/100000000),[10]), ((-142874209/100000000),[2])]
namespace CoordinateRelation26
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (139783329/100000000)
end CoordinateRelation26
def factor26 : Polynomial := [((220/251),[2, 11]), ((-13085615579/25100000000),[5, 10]), ((13085615579/25100000000),[2, 5]), ((-139783329/100000000),[4, 11]), ((139783329/100000000),[10]), ((-139783329/100000000),[2])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-358429/1000000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-141849/1000000),[])]
def factor33 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-346853/1000000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-140391/500000),[])]
def factor38 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (4237/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((4237/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (9209/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((9209/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (672151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((672151/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (327849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((327849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (113261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((113261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (346853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((346853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (28717/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((28717/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (1171/2000) (142874209/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (1171/2000) (342827/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (342827/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (229/400) (139783329/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (229/400) (327849/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (327849/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (358429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((358429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (141849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((141849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (346853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((346853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨29, true, (140391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((140391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((35181/250000),(349353/1000000)), ((166717/1000000),(39797/100000)), ((149141/200000),(824173/1000000)), ((12661/25000),(167413/250000)), ((149141/200000),(824173/1000000)), ((684149/1000000),(422513/500000)), ((79873/500000),(76217/250000)), ((102829/250000),(586437/1000000)), ((465143/1000000),(323987/500000)), ((324613/500000),(198177/250000)), ((927693/1000000),1), ((35181/250000),(4749/15625)), ((8963/40000),(5499/12500)), ((220327/250000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(456229/1000000)), ((543771/1000000),(220/251)), ((23343/55000),(761411/1000000)), ((45469/62500),(220/251)), ((141441/250000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((357081/500000),1), ((31/251),(31657/55000)), ((35743/250000),(122443/250000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(122443/250000)⟩, ⟨1,1,false,(456229/1000000)⟩, ⟨1,2,true,(543771/1000000)⟩, ⟨2,4,true,(45469/62500)⟩, ⟨2,5,true,(141441/250000)⟩, ⟨3,12,true,(35743/250000)⟩, ⟨4,10,true,(357081/500000)⟩, ⟨5,3,false,(761411/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(456229/1000000)), ((543771/1000000),(220/251)), ((23343/55000),(89/125)), ((45469/62500),(220/251)), ((141441/250000),(174643/200000)), ((7753/62500),(8311/20000)), ((88279/250000),(643527/1000000)), ((23259/62500),(220/251)), ((502611/1000000),(220/251)), ((357081/500000),1), ((31/251),(31657/55000)), ((35743/250000),(122443/250000)), ((7427/10000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(89/125)⟩, ⟨7,5,false,(174643/200000)⟩, ⟨7,13,true,(7427/10000)⟩, ⟨8,6,true,(7753/62500)⟩, ⟨9,6,false,(8311/20000)⟩, ⟨9,7,false,(643527/1000000)⟩, ⟨10,8,true,(23259/62500)⟩, ⟨11,9,true,(502611/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(461163/1000000)), ((31/251),(456229/1000000)), ((45469/62500),(220/251)), ((23343/55000),(89/125)), ((45469/62500),(220/251)), ((141441/250000),(174643/200000)), ((7753/62500),(94957/250000)), ((176829/500000),(643527/1000000)), ((24671/62500),(731589/1000000)), ((4279/8000),(220/251)), ((357081/500000),1), ((31/251),(31657/55000)), ((35743/250000),(122443/250000)), ((7427/10000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(4279/8000)⟩, ⟨13,8,false,(731589/1000000)⟩, ⟨14,6,false,(76963/200000)⟩, ⟨15,6,false,(94957/250000)⟩, ⟨16,0,false,(461163/1000000)⟩, ⟨16,7,true,(176829/500000)⟩, ⟨17,8,true,(24671/62500)⟩, ⟨18,2,true,(45469/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(88827/200000)), ((31273/250000),(456229/1000000)), ((45469/62500),(84197/100000)), ((92959/200000),(89/125)), ((45469/62500),(84197/100000)), ((565867/1000000),(866953/1000000)), ((7753/62500),(94957/250000)), ((176829/500000),(643527/1000000)), ((24671/62500),(731589/1000000)), ((4279/8000),(220/251)), ((357081/500000),1), ((31/251),(370711/1000000)), ((35743/250000),(122443/250000)), ((7427/10000),1)]
def cutGroup3 : List Cut := [⟨19,2,false,(84197/100000)⟩, ⟨19,3,true,(92959/200000)⟩, ⟨19,11,false,(370711/1000000)⟩, ⟨20,4,false,(84197/100000)⟩, ⟨21,5,false,(866953/1000000)⟩, ⟨22,1,true,(31273/250000)⟩, ⟨23,5,true,(565867/1000000)⟩, ⟨24,0,false,(88827/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129729/1000000),(441251/1000000)), ((31537/250000),(10427/25000)), ((45469/62500),(84197/100000)), ((92959/200000),(89/125)), ((45469/62500),(84197/100000)), ((565867/1000000),(866953/1000000)), ((7753/62500),(94957/250000)), ((176829/500000),(643527/1000000)), ((24671/62500),(731589/1000000)), ((4279/8000),(220/251)), ((769979/1000000),1), ((406/3125),(370711/1000000)), ((35743/250000),(452483/1000000)), ((7427/10000),1)]
def cutGroup4 : List Cut := [⟨25,10,true,(381987/500000)⟩, ⟨26,10,true,(769979/1000000)⟩, ⟨27,0,true,(129729/1000000)⟩, ⟨28,1,true,(31537/250000)⟩, ⟨29,0,false,(441251/1000000)⟩, ⟨0,12,false,(452483/1000000)⟩, ⟨30,11,true,(406/3125)⟩, ⟨1,1,false,(10427/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129729/1000000),(441251/1000000)), ((31537/250000),(10427/25000)), ((45469/62500),(840229/1000000)), ((471209/1000000),(169863/250000)), ((736497/1000000),(84197/100000)), ((130349/200000),(866953/1000000)), ((7753/62500),(94957/250000)), ((176829/500000),(643527/1000000)), ((24671/62500),(731589/1000000)), ((4279/8000),(220/251)), ((226961/250000),1), ((406/3125),(370711/1000000)), ((205217/1000000),(452483/1000000)), ((7427/10000),1)]
def cutGroup5 : List Cut := [⟨2,4,true,(736497/1000000)⟩, ⟨2,5,true,(130349/200000)⟩, ⟨3,12,true,(205217/1000000)⟩, ⟨4,2,false,(840229/1000000)⟩, ⟨4,3,true,(471209/1000000)⟩, ⟨4,10,true,(226961/250000)⟩, ⟨5,3,false,(135959/200000)⟩, ⟨6,3,false,(169863/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129729/1000000),(441251/1000000)), ((31537/250000),(10427/25000)), ((45469/62500),(840229/1000000)), ((471209/1000000),(169863/250000)), ((736497/1000000),(84197/100000)), ((130349/200000),(853947/1000000)), ((64207/500000),(94957/250000)), ((176829/500000),(612753/1000000)), ((24671/62500),(669253/1000000)), ((306333/500000),(40619/50000)), ((226961/250000),1), ((406/3125),(370711/1000000)), ((205217/1000000),(452483/1000000)), ((847081/1000000),1)]
def cutGroup6 : List Cut := [⟨7,5,false,(853947/1000000)⟩, ⟨7,13,true,(847081/1000000)⟩, ⟨8,6,true,(64207/500000)⟩, ⟨9,7,false,(612753/1000000)⟩, ⟨31,9,false,(853947/1000000)⟩, ⟨32,9,false,(40619/50000)⟩, ⟨12,9,true,(306333/500000)⟩, ⟨13,8,false,(669253/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((129729/1000000),(79831/200000)), ((31537/250000),(10427/25000)), ((736497/1000000),(840229/1000000)), ((471209/1000000),(169863/250000)), ((736497/1000000),(84197/100000)), ((130349/200000),(853947/1000000)), ((18067/125000),(16529/50000)), ((194789/500000),(612753/1000000)), ((221929/500000),(669253/1000000)), ((306333/500000),(40619/50000)), ((226961/250000),1), ((406/3125),(370711/1000000)), ((205217/1000000),(452483/1000000)), ((847081/1000000),1)]
def cutGroup7 : List Cut := [⟨33,6,true,(18067/125000)⟩, ⟨14,6,false,(172887/500000)⟩, ⟨34,8,true,(103079/250000)⟩, ⟨15,6,false,(16529/50000)⟩, ⟨16,0,false,(79831/200000)⟩, ⟨16,7,true,(194789/500000)⟩, ⟨17,8,true,(221929/500000)⟩, ⟨18,2,true,(736497/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130237/1000000),(79831/200000)), ((31537/250000),(10427/25000)), ((736497/1000000),(207667/250000)), ((241587/500000),(169863/250000)), ((736497/1000000),(207667/250000)), ((130349/200000),(212827/250000)), ((18067/125000),(16529/50000)), ((194789/500000),(612753/1000000)), ((221929/500000),(669253/1000000)), ((306333/500000),(40619/50000)), ((226961/250000),1), ((130237/1000000),(65303/200000)), ((205217/1000000),(452483/1000000)), ((847081/1000000),1)]
def cutGroup8 : List Cut := [⟨18,4,false,(840229/1000000)⟩, ⟨35,0,true,(130237/1000000)⟩, ⟨36,11,true,(130237/1000000)⟩, ⟨19,2,false,(207667/250000)⟩, ⟨19,3,true,(241587/500000)⟩, ⟨19,11,false,(65303/200000)⟩, ⟨20,4,false,(207667/250000)⟩, ⟨21,5,false,(212827/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16567/125000),(79831/200000)), ((166717/1000000),(39797/100000)), ((736497/1000000),(207667/250000)), ((241587/500000),(169863/250000)), ((149141/200000),(207667/250000)), ((684149/1000000),(212827/250000)), ((18067/125000),(16529/50000)), ((194789/500000),(612753/1000000)), ((221929/500000),(669253/1000000)), ((306333/500000),(40619/50000)), ((226961/250000),1), ((14007/100000),(65303/200000)), ((205217/1000000),(5499/12500)), ((847081/1000000),1)]
def cutGroup9 : List Cut := [⟨22,1,true,(64487/500000)⟩, ⟨27,0,true,(16567/125000)⟩, ⟨37,1,true,(166717/1000000)⟩, ⟨0,12,false,(5499/12500)⟩, ⟨30,11,true,(14007/100000)⟩, ⟨1,1,false,(39797/100000)⟩, ⟨2,4,true,(149141/200000)⟩, ⟨2,5,true,(684149/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16567/125000),(79831/200000)), ((166717/1000000),(39797/100000)), ((736497/1000000),(827581/1000000)), ((493007/1000000),(167413/250000)), ((149141/200000),(207667/250000)), ((684149/1000000),(169337/200000)), ((18067/125000),(16529/50000)), ((194789/500000),(586437/1000000)), ((221929/500000),(669253/1000000)), ((306333/500000),(40619/50000)), ((927693/1000000),1), ((14007/100000),(65303/200000)), ((8963/40000),(5499/12500)), ((220327/250000),1)]
def cutGroup10 : List Cut := [⟨3,12,true,(8963/40000)⟩, ⟨4,2,false,(827581/1000000)⟩, ⟨4,3,true,(493007/1000000)⟩, ⟨4,10,true,(927693/1000000)⟩, ⟨5,3,false,(167413/250000)⟩, ⟨7,5,false,(169337/200000)⟩, ⟨7,13,true,(220327/250000)⟩, ⟨9,7,false,(586437/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((16567/125000),(79831/200000)), ((166717/1000000),(39797/100000)), ((736497/1000000),(827581/1000000)), ((493007/1000000),(167413/250000)), ((149141/200000),(207667/250000)), ((684149/1000000),(169337/200000)), ((79873/500000),(76217/250000)), ((194789/500000),(586437/1000000)), ((221929/500000),(323987/500000)), ((324613/500000),(198177/250000)), ((927693/1000000),1), ((14007/100000),(65303/200000)), ((8963/40000),(5499/12500)), ((220327/250000),1)]
def cutGroup11 : List Cut := [⟨32,9,false,(799443/1000000)⟩, ⟨38,9,false,(198177/250000)⟩, ⟨12,9,true,(324613/500000)⟩, ⟨39,6,true,(14777/100000)⟩, ⟨13,8,false,(323987/500000)⟩, ⟨33,6,true,(79873/500000)⟩, ⟨14,6,false,(82393/250000)⟩, ⟨15,6,false,(76217/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((35181/250000),(349353/1000000)), ((166717/1000000),(39797/100000)), ((149141/200000),(824173/1000000)), ((493007/1000000),(167413/250000)), ((149141/200000),(827581/1000000)), ((684149/1000000),(169337/200000)), ((79873/500000),(76217/250000)), ((102829/250000),(586437/1000000)), ((465143/1000000),(323987/500000)), ((324613/500000),(198177/250000)), ((927693/1000000),1), ((35181/250000),(65303/200000)), ((8963/40000),(5499/12500)), ((220327/250000),1)]
def cutGroup12 : List Cut := [⟨40,8,true,(465143/1000000)⟩, ⟨16,0,false,(349353/1000000)⟩, ⟨16,7,true,(102829/250000)⟩, ⟨18,2,true,(149141/200000)⟩, ⟨18,4,false,(827581/1000000)⟩, ⟨35,0,true,(35181/250000)⟩, ⟨36,11,true,(35181/250000)⟩, ⟨19,2,false,(824173/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨19,3,true,(12661/25000)⟩, ⟨19,11,false,(4749/15625)⟩, ⟨20,4,false,(824173/1000000)⟩, ⟨21,5,false,(422513/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (0,5,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-48264487243/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-64737825441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14965774131/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-10478882593/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-15639346061/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-109357138197/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-6249751763/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-304328811997/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-57746307829/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-133962364327/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-6486500421/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-440837/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-97731/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-41305021243/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-10883553147/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12108494737/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((22539803833/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-95528567203/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1321896091/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((18756538621/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-5588422587/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-73821270083/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (6,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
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

def seeds : List Endpoint := [⟨157, false, (65448049019/250000000000)⟩, ⟨145, false, (462313959657/1000000000000)⟩, ⟨135, false, (824173/1000000)⟩, ⟨125, false, (379061308139/500000000000)⟩, ⟨123, false, (17361481683/31250000000)⟩, ⟨15, false, (290233346123/500000000000)⟩, ⟨25, false, (546865296659/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨156, true, (61660130403/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (149141/200000)⟩, ⟨134, true, (537686040343/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (61342614927/100000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (149141/200000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (65448049019/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((65448049019/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (462313959657/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((462313959657/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (824173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((824173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (379061308139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((379061308139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (17361481683/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((17361481683/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (290233346123/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((290233346123/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (546865296659/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((546865296659/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (61660130403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-61660130403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (149141/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-149141/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (537686040343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-537686040343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (61342614927/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-61342614927/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (149141/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-149141/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (1,[256, 157]), (-1,[257, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(1,[135, 167]), (-1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 18, 8], ⟨15, true, (7733/25000)⟩⟩, ⟨.polynomial 1, [4, 16, 14], ⟨156, false, (386123/1000000)⟩⟩, ⟨.polynomial 2, [1, 16, 21, 18, 2], ⟨25, true, (356423/1000000)⟩⟩, ⟨.polynomial 2, [2, 17, 22, 19, 9], ⟨157, true, (2666/15625)⟩⟩, ⟨.polynomial 3, [20, 11, 18, 12, 4], ⟨256, true, (290347/1000000)⟩⟩, ⟨.polynomial 4, [22, 15, 18, 17, 9], ⟨146, true, (48173/250000)⟩⟩, ⟨.polynomial 5, [22, 16, 19, 17, 4], ⟨123, true, (346761/1000000)⟩⟩, ⟨.polynomial 5, [23, 17, 20, 18, 11], ⟨156, true, (241001/1000000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (241001/1000000)⟩, ⟨123, true, (346761/1000000)⟩, ⟨146, true, (48173/250000)⟩, ⟨256, true, (290347/1000000)⟩, ⟨157, true, (2666/15625)⟩, ⟨25, true, (356423/1000000)⟩, ⟨156, false, (386123/1000000)⟩, ⟨15, true, (7733/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [20, 4, 19, 17, 9], ⟨137, true, (10889/31250)⟩⟩, ⟨.polynomial 7, [19, 5, 0, 1, 11], ⟨167, true, (15143/125000)⟩⟩, ⟨.polynomial 8, [3, 30, 20, 7, 23, 31, 15], ⟨236, true, (46427/200000)⟩⟩, ⟨.polynomial 9, [6, 20, 18, 28, 25, 5, 12], ⟨267, true, (220567/1000000)⟩⟩, ⟨.polynomial 10, [15, 25, 4], ⟨256, false, (212061/500000)⟩⟩, ⟨.polynomial 11, [27, 1, 20], ⟨256, true, (406567/1000000)⟩⟩, ⟨.polynomial 11, [1, 28, 21], ⟨267, false, (119061/500000)⟩⟩, ⟨.polynomial 12, [28, 3, 5], ⟨127, true, (434711/1000000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (434711/1000000)⟩, ⟨267, false, (119061/500000)⟩, ⟨256, true, (406567/1000000)⟩, ⟨256, false, (212061/500000)⟩, ⟨267, true, (220567/1000000)⟩, ⟨236, true, (46427/200000)⟩, ⟨167, true, (15143/125000)⟩, ⟨137, true, (10889/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 1,7, true⟩, [20, 26, 29, 5, 0, 7], ⟨167, true, (65549/500000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (65549/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨125, false, (379061308139/500000000000)⟩, ⟨156, true, (241001/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (406567/1000000)⟩, ⟨267, false, (119061/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨167, true, (65549/500000)⟩]
def zeroTest : BaryTest := ⟨(2,5,1),6,6,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-95335026662521/189530654069500000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate2 (⟨125, false, (379061308139/500000000000)⟩) (by decide +kernel), hstate2 (⟨156, true, (241001/1000000)⟩) (by decide +kernel), hstate2 (⟨126, true, (93/1000)⟩) (by decide +kernel), hstate2 (⟨256, true, (406567/1000000)⟩) (by decide +kernel), hstate2 (⟨267, false, (119061/500000)⟩) (by decide +kernel), hstate2 (⟨567, true, (93/1000)⟩) (by decide +kernel), hstate2 (⟨167, true, (65549/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAPS hBFQ hBHP hBPS
  exact Stage1.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmppmm
