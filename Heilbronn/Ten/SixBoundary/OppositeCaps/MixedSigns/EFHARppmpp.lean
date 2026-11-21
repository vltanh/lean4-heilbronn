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

/-! The scalar contradiction of the HA/EF route Rppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppmpp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,5,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,5,2) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (-1,[46, 147]), (1,[47, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(1,[14, 479]), (-1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(1,[46, 156]), (-1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (-1,[126, 35]), (1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (-1,[157, 24]), (1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [[(-1,[145, 69]), (1,[156, 49]), (-1,[146, 59]), (-1,[456, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 8 0 3 4 9
def clause : Clause := [[(1,[34, 289]), (-1,[349, 28]), (-1,[49, 238]), (-1,[39, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (1,[124, 57]), (-1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 2 4 1
def clause : Clause := [[(-1,[24, 158]), (1,[124, 58]), (-1,[14, 258]), (-1,[12, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (1,4,3,2,0) false (25281/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(1,[47, 167]), (-1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (1,[239, 57]), (-1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (1,[289, 57]), (-1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 7 0 4 1 9
def clause : Clause := [[(-1,[14, 579]), (-1,[149, 57]), (-1,[19, 457]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 6 0 4 5 9
def clause : Clause := [[(-1,[45, 169]), (-1,[459, 16]), (-1,[59, 146]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,2,1,6,7⟩
def clause : Clause := [[(-1,[12, 67]), (1,[26, 17]), (-1,[27, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(-1,[24, 16]), (-1,[12, 46]), (1,[26, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(-1,[145]), (1,[149]), (1,[459]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [[(-1,[13, 67]), (1,[36, 17]), (-1,[37, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (1,[123, 57]), (-1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (9,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(-1,[25]), (1,[57]), (1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (1,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (-1,[123, 56]), (1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (1,[157, 49]), (-1,[147, 59]), (-1,[457, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (1,[128, 57]), (-1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (1,[79]), (-1,[59]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(1,[12, 168]), (-1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (-1,[127, 169]), (1,[129, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [[(-1,[126, 79]), (-1,[169, 27]), (1,[269, 17]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [[(-1,[23, 168]), (-1,[238, 16]), (-1,[38, 126]), (1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨0,2,4,7,9⟩
def clause : Clause := [[(-1,[24, 79]), (1,[27, 49]), (-1,[29, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (-1,[126, 469]), (1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,2,1,6,7⟩
def clause : Clause := [[(1,[129, 679]), (-1,[269, 179]), (-1,[279, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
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
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    signed_clause hs C87.terms (by simpa [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 51, 26], ⟨46, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [9, 54, 52], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 2, [9, 55, 49], ⟨569, false, (47399/100000)⟩⟩, ⟨.polynomial 3, [68, 59, 67, 64, 15], ⟨24, true, (217379/1000000)⟩⟩, ⟨.polynomial 4, [69, 58, 68, 64, 16], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 5, [1, 55, 69, 60, 15], ⟨29, true, (283991/1000000)⟩⟩, ⟨.polynomial 6, [67, 56, 65, 61, 16], ⟨39, true, (146041/500000)⟩⟩, ⟨.polynomial 7, [67, 54, 0, 60, 14], ⟨36, true, (57897/500000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (57897/500000)⟩, ⟨39, true, (146041/500000)⟩, ⟨29, true, (283991/1000000)⟩, ⟨25, true, (32903/125000)⟩, ⟨24, true, (217379/1000000)⟩, ⟨569, false, (47399/100000)⟩, ⟨156, false, (47399/100000)⟩, ⟨46, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 59, 64, 61, 16], ⟨46, true, (68553/500000)⟩⟩, ⟨.polynomial 9, [74, 50, 73, 54, 25], ⟨123, true, (160407/1000000)⟩⟩, ⟨.polynomial 10, [75, 48, 4, 55, 26], ⟨239, true, (25473/200000)⟩⟩, ⟨.polynomial 11, [7, 37, 2, 54, 21], ⟨246, true, (21089/125000)⟩⟩, ⟨.polynomial 12, [73, 40, 69, 47, 14], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 13, [69, 36, 4, 38, 14], ⟨47, true, (923/6250)⟩⟩, ⟨.polynomial 14, [0, 38, 69, 39, 24], ⟨479, true, (51977/500000)⟩⟩, ⟨.polynomial 15, [58, 38, 3, 40, 16], ⟨247, true, (5801/50000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (5801/50000)⟩, ⟨479, true, (51977/500000)⟩, ⟨47, true, (923/6250)⟩, ⟨48, true, (1736/15625)⟩, ⟨246, true, (21089/125000)⟩, ⟨239, true, (25473/200000)⟩, ⟨123, true, (160407/1000000)⟩, ⟨46, true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 48, 56, 49, 22], ⟨157, true, (109031/1000000)⟩⟩, ⟨.polynomial 17, [73, 37, 67, 48, 25], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 18, [8, 44, 55, 54, 22], ⟨136, true, (48969/500000)⟩⟩, ⟨.polynomial 19, [62, 37, 56, 1, 20], ⟨129, true, (106511/1000000)⟩⟩, ⟨.polynomial 20, [53, 38, 1, 40, 18], ⟨139, true, (123141/1000000)⟩⟩, ⟨.polynomial 21, [74, 47, 72, 51, 20], ⟨156, true, (8513/62500)⟩⟩, ⟨.polynomial 22, [63, 14, 0, 87, 59, 82, 34], ⟨256, true, (19473/125000)⟩⟩, ⟨.polynomial 23, [68, 9, 55, 19, 63, 84, 34], ⟨237, true, (127141/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (127141/1000000)⟩, ⟨256, true, (19473/125000)⟩, ⟨156, true, (8513/62500)⟩, ⟨139, true, (123141/1000000)⟩, ⟨129, true, (106511/1000000)⟩, ⟨136, true, (48969/500000)⟩, ⟨149, true, (23039/200000)⟩, ⟨157, true, (109031/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [65, 10, 7, 20, 64, 80, 35], ⟨127, true, (101733/500000)⟩⟩, ⟨.polynomial 25, [65, 12, 44, 21, 64, 11, 36], ⟨278, true, (103987/1000000)⟩⟩, ⟨.polynomial 26, [63, 81, 44, 22, 6, 17, 36], ⟨269, true, (32989/250000)⟩⟩, ⟨.polynomial 27, [58, 74, 53, 79, 57, 77, 36], ⟨156, true, (6867/50000)⟩⟩, ⟨.polynomial 28, [14, 67, 50, 23, 15, 68, 33], ⟨78, true, (55083/500000)⟩⟩, ⟨.polynomial 29, [55, 69, 52, 70, 54, 6, 34], ⟨167, true, (21239/200000)⟩⟩, ⟨.polynomial 30, [83, 10, 77, 71, 82, 67, 45], ⟨569, true, (31699/200000)⟩⟩, ⟨.polynomial 31, [80, 11, 77, 68, 78, 6, 46], ⟨679, true, (63191/500000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (63191/500000)⟩, ⟨569, true, (31699/200000)⟩, ⟨167, true, (21239/200000)⟩, ⟨78, true, (55083/500000)⟩, ⟨156, true, (6867/50000)⟩, ⟨269, true, (32989/250000)⟩, ⟨278, true, (103987/1000000)⟩, ⟨127, true, (101733/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 94, 87, 76, 25, 74, 46], ⟨289, true, (27127/200000)⟩⟩, ⟨.polynomial 33, [29, 16, 89, 73, 97, 62, 37], ⟨57, true, (3257/25000)⟩⟩, ⟨.polynomial 34, [30, 55, 90, 73, 98, 62, 38], ⟨58, true, (62309/200000)⟩⟩, ⟨.polynomial 35, [100, 7, 80, 86, 95, 72, 51], ⟨136, true, (25501/200000)⟩⟩, ⟨.polynomial 36, [101, 5, 81, 83, 96, 9, 52], ⟨369, true, (160261/1000000)⟩⟩, ⟨.polynomial 37, [76, 84, 2, 10, 99, 6, 53], ⟨689, true, (59273/500000)⟩⟩, ⟨.polynomial 38, [101, 85, 11], ⟨29, true, (79489/250000)⟩⟩, ⟨.polynomial 39, [31, 86, 2], ⟨39, true, (73811/200000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (73811/200000)⟩, ⟨29, true, (79489/250000)⟩, ⟨689, true, (59273/500000)⟩, ⟨369, true, (160261/1000000)⟩, ⟨136, true, (25501/200000)⟩, ⟨58, true, (62309/200000)⟩, ⟨57, true, (3257/25000)⟩, ⟨289, true, (27127/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [50, 31, 91], ⟨146, false, (522883/1000000)⟩⟩, ⟨.polynomial 41, [51, 27, 66], ⟨17, false, (512309/1000000)⟩⟩, ⟨.polynomial 42, [95, 93, 14], ⟨15, true, (16167/50000)⟩⟩, ⟨.polynomial 43, [96, 90, 12], ⟨59, true, (68899/200000)⟩⟩, ⟨.polynomial 44, [10, 15, 63], ⟨58, true, (166723/500000)⟩⟩, ⟨.polynomial 45, [96, 94, 15], ⟨17, true, (58439/200000)⟩⟩, ⟨.polynomial 46, [94, 93, 8], ⟨89, true, (152273/500000)⟩⟩, ⟨.polynomial 47, [23, 87, 79], ⟨235, true, (313141/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (313141/1000000)⟩, ⟨89, true, (152273/500000)⟩, ⟨17, true, (58439/200000)⟩, ⟨58, true, (166723/500000)⟩, ⟨59, true, (68899/200000)⟩, ⟨15, true, (16167/50000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨146, false, (522883/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨235, true, (313141/1000000)⟩, ⟨89, true, (152273/500000)⟩, ⟨17, true, (58439/200000)⟩, ⟨58, true, (166723/500000)⟩, ⟨59, true, (68899/200000)⟩, ⟨15, true, (16167/50000)⟩, ⟨17, false, (512309/1000000)⟩, ⟨146, false, (522883/1000000)⟩, ⟨39, true, (73811/200000)⟩, ⟨29, true, (79489/250000)⟩, ⟨136, true, (25501/200000)⟩, ⟨57, true, (3257/25000)⟩, ⟨289, true, (27127/200000)⟩, ⟨679, true, (63191/500000)⟩, ⟨167, true, (21239/200000)⟩, ⟨269, true, (32989/250000)⟩, ⟨278, true, (103987/1000000)⟩, ⟨127, true, (101733/500000)⟩, ⟨139, true, (123141/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨247, true, (5801/50000)⟩, ⟨479, true, (51977/500000)⟩, ⟨47, true, (923/6250)⟩, ⟨48, true, (1736/15625)⟩, ⟨239, true, (25473/200000)⟩, ⟨123, true, (160407/1000000)⟩, ⟨46, true, (68553/500000)⟩, ⟨24, true, (217379/1000000)⟩, ⟨569, false, (47399/100000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 18, 21, 22, 23, 27, 30, 31, 32, 33, 34, 35, 37, 38, 39, 44, 45, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 71, 73, 75, 76, 77, 78, 80, 81, 83, 84, 85, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 101, 104, 106, 108, 109, 110, 111, 112, 113] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 60, 53], ⟨245, true, (15101/50000)⟩⟩, ⟨.polynomial 49, [61, 17, 48], ⟨258, true, (289987/1000000)⟩⟩, ⟨.polynomial 50, [52, 51, 16], ⟨146, true, (58439/200000)⟩⟩, ⟨.polynomial 51, [52, 25, 16], ⟨469, true, (40417/125000)⟩⟩, ⟨.polynomial 52, [4, 38], ⟨234, true, (101931/1000000)⟩⟩, ⟨.polynomial 53, [59, 12], ⟨145, true, (27279/200000)⟩⟩, ⟨.polynomial 54, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 55, [], ⟨19, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, true, (27279/200000)⟩, ⟨234, true, (101931/1000000)⟩, ⟨469, true, (40417/125000)⟩, ⟨146, true, (58439/200000)⟩, ⟨258, true, (289987/1000000)⟩, ⟨245, true, (15101/50000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [51, 67, 77, 84, 16, 33, 26], ⟨369, true, (35363/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [52, 68, 78, 85, 14, 70], ⟨156, true, (72577/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [53, 69, 79, 86, 21, 70, 30], ⟨567, true, (104439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [54, 70, 80, 87, 13, 28], ⟨167, true, (53179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [55, 71, 81, 88, 13, 24, 57], ⟨689, true, (147541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [53, 66, 24, 36, 88, 75, 11], ⟨278, true, (3379/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [53, 11, 83, 41, 18, 65, 62], ⟨569, true, (190591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [54, 65, 17, 38, 43, 78], ⟨247, true, (15227/125000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (15227/125000)⟩, ⟨569, true, (190591/1000000)⟩, ⟨278, true, (3379/25000)⟩, ⟨689, true, (147541/1000000)⟩, ⟨167, true, (53179/500000)⟩, ⟨567, true, (104439/1000000)⟩, ⟨156, true, (72577/500000)⟩, ⟨369, true, (35363/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 66, 18, 39, 20, 67, 64], ⟨579, true, (124061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [54, 7, 86, 87, 95, 17, 43], ⟨236, true, (66759/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 8, 87, 88, 46, 17, 81], ⟨246, true, (266907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [55, 4, 84, 89, 92, 27], ⟨36, true, (1583/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [56, 5, 85, 90, 60, 13], ⟨456, false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [57, 6, 86, 91, 60, 15, 40], ⟨146, false, (31583/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [58, 7, 87, 92, 59, 70], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [29, 11, 90, 92, 94, 46], ⟨46, true, (152791/1000000)⟩⟩]
def state8 : List Endpoint := [⟨46, true, (152791/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (31583/62500)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, true, (1583/12500)⟩, ⟨246, true, (266907/1000000)⟩, ⟨236, true, (66759/500000)⟩, ⟨579, true, (124061/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [58, 77, 84, 8, 101, 95, 29], ⟨17, true, (171381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [59, 78, 85, 9, 101, 1, 95], ⟨67, true, (50529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [60, 79, 86, 10, 85, 23, 16], ⟨167, true, (25811/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [61, 80, 87, 11, 42, 23, 12], ⟨679, true, (84051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [7, 17, 77, 81, 52, 31, 94], ⟨78, true, (8669/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [8, 18, 78, 82, 24, 29, 11], ⟨237, true, (36121/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [8, 3, 79, 80, 101, 6], ⟨47, true, (77921/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [9, 4, 80, 81, 71, 36, 101], ⟨57, false, (89851/250000)⟩⟩]
def state9 : List Endpoint := [⟨57, false, (89851/250000)⟩, ⟨47, true, (77921/500000)⟩, ⟨237, true, (36121/250000)⟩, ⟨78, true, (8669/62500)⟩, ⟨679, true, (84051/500000)⟩, ⟨167, true, (25811/200000)⟩, ⟨67, true, (50529/500000)⟩, ⟨17, true, (171381/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, false, (89851/250000)⟩, ⟨47, true, (77921/500000)⟩, ⟨237, true, (36121/250000)⟩, ⟨78, true, (8669/62500)⟩, ⟨679, true, (84051/500000)⟩, ⟨167, true, (25811/200000)⟩, ⟨67, true, (50529/500000)⟩, ⟨17, true, (171381/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (31583/62500)⟩, ⟨36, true, (1583/12500)⟩, ⟨246, true, (266907/1000000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨569, true, (190591/1000000)⟩, ⟨278, true, (3379/25000)⟩, ⟨689, true, (147541/1000000)⟩, ⟨567, true, (104439/1000000)⟩, ⟨369, true, (35363/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, true, (27279/200000)⟩, ⟨29, true, (79489/250000)⟩, ⟨136, true, (25501/200000)⟩, ⟨57, true, (3257/25000)⟩, ⟨149, true, (23039/200000)⟩, ⟨569, false, (47399/100000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 18, 19, 21, 23, 24, 25, 26, 41, 42, 43, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [63, 39], ⟨124, true, (508099/1000000)⟩⟩, ⟨.polynomial 57, [7, 46], ⟨14, true, (175227/250000)⟩⟩, ⟨.polynomial 58, [8, 47], ⟨49, true, (175227/250000)⟩⟩, ⟨.polynomial 59, [13, 61, 20], ⟨39, true, (79291/200000)⟩⟩, ⟨.polynomial 60, [5, 27, 53], ⟨45, true, (189561/500000)⟩⟩, ⟨.polynomial 61, [40, 12, 51], ⟨47, false, (317227/1000000)⟩⟩, ⟨.polynomial 61, [41, 7, 52], ⟨17, false, (504147/1000000)⟩⟩, ⟨.polynomial 62, [30, 10, 50], ⟨58, true, (5656/15625)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (5656/15625)⟩, ⟨17, false, (504147/1000000)⟩, ⟨47, false, (317227/1000000)⟩, ⟨45, true, (189561/500000)⟩, ⟨39, true, (79291/200000)⟩, ⟨49, true, (175227/250000)⟩, ⟨14, true, (175227/250000)⟩, ⟨124, true, (508099/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [70, 66, 21], ⟨59, true, (376591/1000000)⟩⟩, ⟨.polynomial 63, [68, 67, 24], ⟨89, true, (333541/1000000)⟩⟩, ⟨.polynomial 64, [12, 65, 60], ⟨235, true, (82621/250000)⟩⟩, ⟨.polynomial 65, [66, 25, 54], ⟨258, true, (8029/25000)⟩⟩, ⟨.polynomial 66, [61, 57, 28], ⟨456, true, (290439/1000000)⟩⟩, ⟨.polynomial 67, [59, 58, 18], ⟨146, true, (63011/200000)⟩⟩, ⟨.polynomial 3, [84, 12, 83, 80, 51], ⟨24, true, (218353/1000000)⟩⟩, ⟨.polynomial 7, [80, 73, 11, 77, 47], ⟨36, true, (130501/1000000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (130501/1000000)⟩, ⟨24, true, (218353/1000000)⟩, ⟨146, true, (63011/200000)⟩, ⟨456, true, (290439/1000000)⟩, ⟨258, true, (8029/25000)⟩, ⟨235, true, (82621/250000)⟩, ⟨89, true, (333541/1000000)⟩, ⟨59, true, (376591/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [14, 22, 17, 77, 9], ⟨46, true, (169247/1000000)⟩⟩, ⟨.polynomial 69, [15, 75, 0, 77, 51], ⟨16, true, (19283/200000)⟩⟩, ⟨.polynomial 70, [80, 8, 10, 76, 50], ⟨68, true, (98007/1000000)⟩⟩, ⟨.polynomial 12, [85, 67, 14, 71, 46], ⟨48, true, (65451/500000)⟩⟩, ⟨.polynomial 13, [18, 65, 3, 66, 29], ⟨47, true, (80071/500000)⟩⟩, ⟨.polynomial 14, [0, 45, 18, 67, 56], ⟨479, true, (55533/500000)⟩⟩, ⟨.polynomial 15, [21, 67, 33, 68, 31], ⟨247, true, (142631/1000000)⟩⟩, ⟨.polynomial 17, [21, 67, 83, 43, 56], ⟨149, true, (23597/200000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (23597/200000)⟩, ⟨247, true, (142631/1000000)⟩, ⟨479, true, (55533/500000)⟩, ⟨47, true, (80071/500000)⟩, ⟨48, true, (65451/500000)⟩, ⟨68, true, (98007/1000000)⟩, ⟨16, true, (19283/200000)⟩, ⟨46, true, (169247/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [23, 66, 78, 0, 33], ⟨129, true, (115223/1000000)⟩⟩, ⟨.polynomial 20, [76, 67, 47, 69, 33], ⟨139, true, (2072/15625)⟩⟩, ⟨.polynomial 71, [33, 71, 32, 72, 20], ⟨167, true, (2033/15625)⟩⟩, ⟨.polynomial 26, [81, 24, 69, 12, 2, 10, 62], ⟨269, true, (69717/500000)⟩⟩, ⟨.polynomial 72, [50, 25, 70, 94, 2, 11, 63], ⟨369, true, (183431/1000000)⟩⟩, ⟨.polynomial 27, [49, 87, 15, 20, 16, 89, 63], ⟨156, true, (188653/1000000)⟩⟩, ⟨.polynomial 73, [100, 42, 26, 85, 51, 80, 30], ⟨239, true, (54241/250000)⟩⟩, ⟨.polynomial 74, [16, 43, 28, 86, 52, 80, 59], ⟨57, true, (34753/250000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (34753/250000)⟩, ⟨239, true, (54241/250000)⟩, ⟨156, true, (188653/1000000)⟩, ⟨369, true, (183431/1000000)⟩, ⟨269, true, (69717/500000)⟩, ⟨167, true, (2033/15625)⟩, ⟨139, true, (2072/15625)⟩, ⟨129, true, (115223/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [99, 44, 22, 87, 53, 75, 32], ⟨289, true, (50171/250000)⟩⟩, ⟨.polynomial 76, [31, 45, 9, 1, 93, 82, 67], ⟨157, true, (66723/500000)⟩⟩, ⟨.polynomial 35, [104, 4, 23, 16, 99, 88, 74], ⟨136, true, (35749/250000)⟩⟩, ⟨.polynomial 77, [30, 77, 82, 17, 26, 21, 69], ⟨156, true, (194049/1000000)⟩⟩, ⟨.polynomial 78, [104, 18, 90], ⟨12, true, (56483/200000)⟩⟩, ⟨.polynomial 38, [105, 95, 9], ⟨29, true, (162717/500000)⟩⟩, ⟨.polynomial 39, [22, 96, 9], ⟨39, true, (101733/250000)⟩⟩, ⟨.polynomial 40, [74, 22, 21], ⟨146, false, (487327/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, false, (487327/1000000)⟩, ⟨39, true, (101733/250000)⟩, ⟨29, true, (162717/500000)⟩, ⟨12, true, (56483/200000)⟩, ⟨156, true, (194049/1000000)⟩, ⟨136, true, (35749/250000)⟩, ⟨157, true, (66723/500000)⟩, ⟨289, true, (50171/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨146, false, (487327/1000000)⟩, ⟨39, true, (101733/250000)⟩, ⟨29, true, (162717/500000)⟩, ⟨12, true, (56483/200000)⟩, ⟨156, true, (194049/1000000)⟩, ⟨136, true, (35749/250000)⟩, ⟨157, true, (66723/500000)⟩, ⟨289, true, (50171/250000)⟩, ⟨57, true, (34753/250000)⟩, ⟨239, true, (54241/250000)⟩, ⟨269, true, (69717/500000)⟩, ⟨167, true, (2033/15625)⟩, ⟨139, true, (2072/15625)⟩, ⟨149, true, (23597/200000)⟩, ⟨247, true, (142631/1000000)⟩, ⟨479, true, (55533/500000)⟩, ⟨47, true, (80071/500000)⟩, ⟨48, true, (65451/500000)⟩, ⟨68, true, (98007/1000000)⟩, ⟨16, true, (19283/200000)⟩, ⟨46, true, (169247/1000000)⟩, ⟨24, true, (218353/1000000)⟩, ⟨456, true, (290439/1000000)⟩, ⟨258, true, (8029/25000)⟩, ⟨235, true, (82621/250000)⟩, ⟨59, true, (376591/1000000)⟩, ⟨49, true, (175227/250000)⟩, ⟨14, true, (175227/250000)⟩, ⟨124, true, (508099/1000000)⟩, ⟨78, true, (8669/62500)⟩, ⟨679, true, (84051/500000)⟩, ⟨67, true, (50529/500000)⟩, ⟨17, true, (171381/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨689, true, (147541/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨569, false, (47399/100000)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 37, 38, 39, 43, 44, 46, 47, 48, 55, 58, 59, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 104, 105, 106, 107, 108, 110] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [47, 16, 58], ⟨17, false, (499847/1000000)⟩⟩, ⟨.polynomial 42, [73, 20, 5], ⟨15, true, (47933/125000)⟩⟩, ⟨.polynomial 44, [10, 31, 57], ⟨58, true, (92679/250000)⟩⟩, ⟨.polynomial 46, [21, 73, 37], ⟨89, true, (84637/250000)⟩⟩, ⟨.polynomial 48, [18, 71, 65], ⟨245, true, (328631/1000000)⟩⟩, ⟨.polynomial 50, [63, 62, 16], ⟨146, true, (19757/62500)⟩⟩, ⟨.polynomial 51, [63, 21, 36], ⟨469, true, (46521/125000)⟩⟩, ⟨.polynomial 52, [31, 49], ⟨234, true, (13447/125000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (13447/125000)⟩, ⟨469, true, (46521/125000)⟩, ⟨146, true, (19757/62500)⟩, ⟨245, true, (328631/1000000)⟩, ⟨89, true, (84637/250000)⟩, ⟨58, true, (92679/250000)⟩, ⟨15, true, (47933/125000)⟩, ⟨17, false, (499847/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 53, [30, 8], ⟨145, true, (76041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [60, 75, 28, 86, 10, 18, 21], ⟨369, true, (210237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [61, 76, 29, 87, 18, 77, 16], ⟨567, true, (1743/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [62, 77, 30, 88, 7, 18, 64], ⟨689, true, (42411/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [60, 73, 20, 28, 88, 80, 35], ⟨278, true, (145953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [60, 7, 32, 33, 38, 72, 69], ⟨569, true, (106027/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [61, 72, 46, 30, 40, 27], ⟨479, true, (5583/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [62, 73, 47, 31, 40, 74, 71], ⟨579, true, (5121/40000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (5121/40000)⟩, ⟨479, true, (5583/50000)⟩, ⟨569, true, (106027/500000)⟩, ⟨278, true, (145953/1000000)⟩, ⟨689, true, (42411/250000)⟩, ⟨567, true, (1743/15625)⟩, ⟨369, true, (210237/1000000)⟩, ⟨145, true, (76041/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [62, 9, 86, 36, 64, 52], ⟨456, false, (524621/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [62, 21, 36, 89, 38, 12, 45], ⟨246, true, (275291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [62, 4, 88, 90, 92, 19], ⟨36, true, (131977/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [63, 5, 89, 91, 16, 15], ⟨68, true, (99943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [64, 6, 90, 92, 98, 44, 29], ⟨236, true, (35983/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [20, 32, 52, 40, 48, 37], ⟨46, true, (172597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [64, 83, 89, 36, 25, 49, 20], ⟨17, true, (89927/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [65, 84, 90, 37, 100, 1, 95], ⟨67, true, (6483/62500)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (6483/62500)⟩, ⟨17, true, (89927/250000)⟩, ⟨46, true, (172597/1000000)⟩, ⟨236, true, (35983/250000)⟩, ⟨68, true, (99943/1000000)⟩, ⟨36, true, (131977/1000000)⟩, ⟨246, true, (275291/1000000)⟩, ⟨456, false, (524621/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [66, 85, 91, 38, 90, 18, 28], ⟨167, true, (143959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 86, 92, 39, 35, 18, 11], ⟨679, true, (185813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [9, 15, 83, 87, 43, 23, 6], ⟨78, true, (77263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [10, 16, 84, 88, 19, 51, 6], ⟨237, true, (30707/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [28, 3, 85, 86, 55, 6], ⟨47, true, (166697/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [29, 4, 86, 87, 77, 27, 101], ⟨57, false, (335719/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [68, 4, 15, 87, 51, 107, 32], ⟨27, true, (34441/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [69, 5, 16, 88, 67, 68], ⟨579, false, (322511/1000000)⟩⟩]
def state18 : List Endpoint := [⟨579, false, (322511/1000000)⟩, ⟨27, true, (34441/200000)⟩, ⟨57, false, (335719/1000000)⟩, ⟨47, true, (166697/1000000)⟩, ⟨237, true, (30707/200000)⟩, ⟨78, true, (77263/500000)⟩, ⟨679, true, (185813/1000000)⟩, ⟨167, true, (143959/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨579, false, (322511/1000000)⟩, ⟨27, true, (34441/200000)⟩, ⟨57, false, (335719/1000000)⟩, ⟨47, true, (166697/1000000)⟩, ⟨237, true, (30707/200000)⟩, ⟨78, true, (77263/500000)⟩, ⟨679, true, (185813/1000000)⟩, ⟨167, true, (143959/1000000)⟩, ⟨67, true, (6483/62500)⟩, ⟨17, true, (89927/250000)⟩, ⟨46, true, (172597/1000000)⟩, ⟨68, true, (99943/1000000)⟩, ⟨36, true, (131977/1000000)⟩, ⟨246, true, (275291/1000000)⟩, ⟨579, true, (5121/40000)⟩, ⟨569, true, (106027/500000)⟩, ⟨278, true, (145953/1000000)⟩, ⟨689, true, (42411/250000)⟩, ⟨567, true, (1743/15625)⟩, ⟨369, true, (210237/1000000)⟩, ⟨145, true, (76041/500000)⟩, ⟨29, true, (162717/500000)⟩, ⟨12, true, (56483/200000)⟩, ⟨136, true, (35749/250000)⟩, ⟨57, true, (34753/250000)⟩, ⟨149, true, (23597/200000)⟩, ⟨16, true, (19283/200000)⟩, ⟨14, true, (175227/250000)⟩, ⟨156, false, (92177/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 34, 35, 37, 40, 45, 51, 59, 65, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [27, 43], ⟨124, true, (513157/1000000)⟩⟩, ⟨.polynomial 57, [9, 50], ⟨14, true, (351789/500000)⟩⟩, ⟨.polynomial 58, [10, 51], ⟨49, true, (351789/500000)⟩⟩, ⟨.polynomial 59, [15, 65, 22], ⟨39, true, (217607/500000)⟩⟩, ⟨.polynomial 60, [7, 28, 57], ⟨45, true, (398709/1000000)⟩⟩, ⟨.polynomial 0, [44, 15, 31], ⟨146, false, (483977/1000000)⟩⟩, ⟨.polynomial 61, [45, 9, 56], ⟨17, false, (123323/250000)⟩⟩, ⟨.polynomial 62, [31, 12, 54], ⟨58, true, (193269/500000)⟩⟩]
def state19 : List Endpoint := [⟨58, true, (193269/500000)⟩, ⟨17, false, (123323/250000)⟩, ⟨146, false, (483977/1000000)⟩, ⟨45, true, (398709/1000000)⟩, ⟨39, true, (217607/500000)⟩, ⟨49, true, (351789/500000)⟩, ⟨14, true, (351789/500000)⟩, ⟨124, true, (513157/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [72, 70, 23], ⟨59, true, (199027/500000)⟩⟩, ⟨.polynomial 63, [20, 71, 26], ⟨89, true, (362587/1000000)⟩⟩, ⟨.polynomial 64, [14, 69, 64], ⟨235, true, (67907/200000)⟩⟩, ⟨.polynomial 65, [70, 27, 58], ⟨258, true, (331953/1000000)⟩⟩, ⟨.polynomial 66, [65, 61, 30], ⟨456, true, (18597/62500)⟩⟩, ⟨.polynomial 67, [63, 62, 20], ⟨146, true, (329959/1000000)⟩⟩, ⟨.polynomial 3, [83, 12, 36, 81, 55], ⟨24, true, (220193/1000000)⟩⟩, ⟨.polynomial 79, [37, 23, 16, 41, 8], ⟨26, true, (93043/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (93043/1000000)⟩, ⟨24, true, (220193/1000000)⟩, ⟨146, true, (329959/1000000)⟩, ⟨456, true, (18597/62500)⟩, ⟨258, true, (331953/1000000)⟩, ⟨235, true, (67907/200000)⟩, ⟨89, true, (362587/1000000)⟩, ⟨59, true, (199027/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [82, 78, 12, 80, 52], ⟨36, true, (135963/1000000)⟩⟩, ⟨.polynomial 68, [15, 25, 20, 43, 10], ⟨46, true, (180527/1000000)⟩⟩, ⟨.polynomial 69, [16, 80, 0, 81, 56], ⟨16, true, (97961/1000000)⟩⟩, ⟨.polynomial 70, [83, 9, 11, 81, 55], ⟨68, true, (2639/25000)⟩⟩, ⟨.polynomial 12, [87, 72, 15, 76, 51], ⟨48, true, (5391/40000)⟩⟩, ⟨.polynomial 13, [19, 70, 3, 71, 15], ⟨47, true, (169887/1000000)⟩⟩, ⟨.polynomial 14, [0, 47, 19, 72, 61], ⟨479, true, (28379/250000)⟩⟩, ⟨.polynomial 15, [22, 72, 36, 73, 17], ⟨247, true, (75753/500000)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (75753/500000)⟩, ⟨479, true, (28379/250000)⟩, ⟨47, true, (169887/1000000)⟩, ⟨48, true, (5391/40000)⟩, ⟨68, true, (2639/25000)⟩, ⟨16, true, (97961/1000000)⟩, ⟨46, true, (180527/1000000)⟩, ⟨36, true, (135963/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [22, 72, 87, 44, 61], ⟨149, true, (30143/250000)⟩⟩, ⟨.polynomial 19, [24, 71, 83, 0, 19], ⟨129, true, (7611/62500)⟩⟩, ⟨.polynomial 20, [81, 72, 49, 74, 54], ⟨139, true, (67867/500000)⟩⟩, ⟨.polynomial 26, [85, 24, 73, 12, 1, 9, 66], ⟨269, true, (17911/125000)⟩⟩, ⟨.polynomial 27, [48, 90, 14, 19, 15, 91, 66], ⟨156, true, (6447/31250)⟩⟩, ⟨.polynomial 73, [98, 43, 25, 88, 50, 83, 31], ⟨239, true, (246177/1000000)⟩⟩, ⟨.polynomial 74, [15, 44, 27, 89, 51, 83, 62], ⟨57, true, (28269/200000)⟩⟩, ⟨.polynomial 75, [99, 45, 21, 90, 52, 78, 33], ⟨289, true, (113029/500000)⟩⟩]
def state22 : List Endpoint := [⟨289, true, (113029/500000)⟩, ⟨57, true, (28269/200000)⟩, ⟨239, true, (246177/1000000)⟩, ⟨156, true, (6447/31250)⟩, ⟨269, true, (17911/125000)⟩, ⟨139, true, (67867/500000)⟩, ⟨129, true, (7611/62500)⟩, ⟨149, true, (30143/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [30, 46, 7, 1, 95, 85, 70], ⟨157, true, (137927/1000000)⟩⟩, ⟨.polynomial 35, [102, 4, 22, 14, 99, 91, 77], ⟨136, true, (147401/1000000)⟩⟩, ⟨.polynomial 77, [29, 80, 85, 15, 25, 20, 72], ⟨156, true, (52879/250000)⟩⟩, ⟨.polynomial 78, [19, 16, 93], ⟨12, true, (71001/250000)⟩⟩, ⟨.polynomial 39, [19, 98, 55], ⟨39, true, (549/1250)⟩⟩, ⟨.polynomial 40, [76, 19, 18], ⟨146, false, (474501/1000000)⟩⟩, ⟨.polynomial 41, [77, 16, 88], ⟨17, false, (245051/500000)⟩⟩, ⟨.polynomial 80, [21, 77, 101], ⟨469, false, (565803/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, false, (565803/1000000)⟩, ⟨17, false, (245051/500000)⟩, ⟨146, false, (474501/1000000)⟩, ⟨39, true, (549/1250)⟩, ⟨12, true, (71001/250000)⟩, ⟨156, true, (52879/250000)⟩, ⟨136, true, (147401/1000000)⟩, ⟨157, true, (137927/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [104, 21, 5], ⟨15, true, (402477/1000000)⟩⟩, ⟨.polynomial 44, [10, 46, 88], ⟨58, true, (388871/1000000)⟩⟩, ⟨.polynomial 46, [22, 104, 59], ⟨89, true, (92051/250000)⟩⟩, ⟨.polynomial 48, [19, 102, 96], ⟨245, true, (168753/500000)⟩⟩, ⟨.polynomial 51, [93, 21, 50], ⟨469, true, (392329/1000000)⟩⟩, ⟨.polynomial 52, [34, 79], ⟨234, true, (110523/1000000)⟩⟩, ⟨.polynomial 53, [33, 8], ⟨145, true, (159537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [90, 105, 28, 31, 10, 17, 20], ⟨369, true, (112907/500000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (112907/500000)⟩, ⟨145, true, (159537/1000000)⟩, ⟨234, true, (110523/1000000)⟩, ⟨469, true, (392329/1000000)⟩, ⟨245, true, (168753/500000)⟩, ⟨89, true, (92051/250000)⟩, ⟨58, true, (388871/1000000)⟩, ⟨15, true, (402477/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨369, true, (112907/500000)⟩, ⟨145, true, (159537/1000000)⟩, ⟨234, true, (110523/1000000)⟩, ⟨469, true, (392329/1000000)⟩, ⟨245, true, (168753/500000)⟩, ⟨89, true, (92051/250000)⟩, ⟨58, true, (388871/1000000)⟩, ⟨15, true, (402477/1000000)⟩, ⟨469, false, (565803/1000000)⟩, ⟨17, false, (245051/500000)⟩, ⟨146, false, (474501/1000000)⟩, ⟨39, true, (549/1250)⟩, ⟨12, true, (71001/250000)⟩, ⟨156, true, (52879/250000)⟩, ⟨136, true, (147401/1000000)⟩, ⟨157, true, (137927/1000000)⟩, ⟨289, true, (113029/500000)⟩, ⟨57, true, (28269/200000)⟩, ⟨239, true, (246177/1000000)⟩, ⟨269, true, (17911/125000)⟩, ⟨149, true, (30143/250000)⟩, ⟨247, true, (75753/500000)⟩, ⟨47, true, (169887/1000000)⟩, ⟨48, true, (5391/40000)⟩, ⟨16, true, (97961/1000000)⟩, ⟨46, true, (180527/1000000)⟩, ⟨26, true, (93043/1000000)⟩, ⟨24, true, (220193/1000000)⟩, ⟨146, true, (329959/1000000)⟩, ⟨258, true, (331953/1000000)⟩, ⟨235, true, (67907/200000)⟩, ⟨59, true, (199027/500000)⟩, ⟨49, true, (351789/500000)⟩, ⟨14, true, (351789/500000)⟩, ⟨124, true, (513157/1000000)⟩, ⟨579, false, (322511/1000000)⟩, ⟨679, true, (185813/1000000)⟩, ⟨167, true, (143959/1000000)⟩, ⟨67, true, (6483/62500)⟩, ⟨17, true, (89927/250000)⟩, ⟨156, false, (92177/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 39, 45, 46, 47, 48, 54, 55, 56, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [55, 70, 24, 26, 17, 71, 15], ⟨567, true, (56509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [56, 71, 25, 27, 6, 17, 58], ⟨689, true, (182127/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [54, 67, 19, 24, 82, 74, 31], ⟨278, true, (151833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,2, false⟩, [54, 31, 27, 28, 30, 15], ⟨26, true, (19347/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [55, 32, 28, 29, 35, 67, 64], ⟨569, true, (113337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [56, 67, 44, 27, 55, 80], ⟨79, false, (525317/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [57, 68, 45, 28, 38, 26], ⟨479, true, (1141/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 69, 46, 29, 38, 70, 67], ⟨579, true, (32669/250000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (32669/250000)⟩, ⟨479, true, (1141/10000)⟩, ⟨79, false, (525317/1000000)⟩, ⟨569, true, (113337/500000)⟩, ⟨26, true, (19347/200000)⟩, ⟨278, true, (151833/1000000)⟩, ⟨689, true, (182127/1000000)⟩, ⟨567, true, (56509/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [58, 11, 82, 33, 60, 50], ⟨456, false, (259347/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 22, 33, 85, 36, 13, 43], ⟨246, true, (278887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [58, 5, 84, 86, 88, 21], ⟨36, true, (34131/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [59, 6, 85, 87, 17, 16], ⟨68, true, (2667/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 7, 86, 88, 93, 42, 30], ⟨236, true, (149323/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [22, 50, 51, 37, 46, 35], ⟨46, true, (91433/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 5,9, true⟩, [8, 50, 88, 52, 62, 49], ⟨569, false, (117481/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [61, 80, 86, 36, 27, 48, 22], ⟨17, true, (45821/125000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (45821/125000)⟩, ⟨569, false, (117481/250000)⟩, ⟨46, true, (91433/500000)⟩, ⟨236, true, (149323/1000000)⟩, ⟨68, true, (2667/25000)⟩, ⟨36, true, (34131/250000)⟩, ⟨246, true, (278887/1000000)⟩, ⟨456, false, (259347/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [62, 81, 87, 37, 12, 2, 92], ⟨67, true, (21123/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [63, 82, 88, 38, 87, 45, 30], ⟨167, true, (1887/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [64, 83, 89, 39, 37, 21, 13], ⟨679, true, (195163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [10, 18, 80, 84, 42, 25, 7], ⟨78, true, (163397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [11, 19, 81, 85, 22, 50, 7], ⟨237, true, (7927/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [31, 3, 82, 83, 54, 7], ⟨47, true, (86869/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [32, 4, 83, 84, 74, 29, 98], ⟨57, false, (20151/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [31, 4, 16, 84, 65, 8], ⟨579, false, (989/3125)⟩⟩]
def state27 : List Endpoint := [⟨579, false, (989/3125)⟩, ⟨57, false, (20151/62500)⟩, ⟨47, true, (86869/500000)⟩, ⟨237, true, (7927/50000)⟩, ⟨78, true, (163397/1000000)⟩, ⟨679, true, (195163/1000000)⟩, ⟨167, true, (1887/12500)⟩, ⟨67, true, (21123/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨579, false, (989/3125)⟩, ⟨57, false, (20151/62500)⟩, ⟨47, true, (86869/500000)⟩, ⟨237, true, (7927/50000)⟩, ⟨78, true, (163397/1000000)⟩, ⟨679, true, (195163/1000000)⟩, ⟨167, true, (1887/12500)⟩, ⟨67, true, (21123/200000)⟩, ⟨17, true, (45821/125000)⟩, ⟨46, true, (91433/500000)⟩, ⟨68, true, (2667/25000)⟩, ⟨36, true, (34131/250000)⟩, ⟨246, true, (278887/1000000)⟩, ⟨579, true, (32669/250000)⟩, ⟨569, true, (113337/500000)⟩, ⟨26, true, (19347/200000)⟩, ⟨278, true, (151833/1000000)⟩, ⟨689, true, (182127/1000000)⟩, ⟨567, true, (56509/500000)⟩, ⟨369, true, (112907/500000)⟩, ⟨145, true, (159537/1000000)⟩, ⟨136, true, (147401/1000000)⟩, ⟨57, true, (28269/200000)⟩, ⟨269, true, (17911/125000)⟩, ⟨149, true, (30143/250000)⟩, ⟨16, true, (97961/1000000)⟩, ⟨14, true, (351789/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 38, 41, 43, 44, 48, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [26, 41], ⟨124, true, (515111/1000000)⟩⟩, ⟨.polynomial 57, [8, 48], ⟨14, true, (141093/200000)⟩⟩, ⟨.polynomial 58, [9, 49], ⟨49, true, (141093/200000)⟩⟩, ⟨.polynomial 81, [18, 28, 59], ⟨12, true, (17981/62500)⟩⟩, ⟨.polynomial 82, [19, 64, 27], ⟨29, true, (333023/1000000)⟩⟩, ⟨.polynomial 59, [16, 65, 24], ⟨39, true, (227669/500000)⟩⟩, ⟨.polynomial 60, [8, 28, 57], ⟨45, true, (408083/1000000)⟩⟩, ⟨.polynomial 0, [45, 16, 32], ⟨146, false, (236081/500000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (236081/500000)⟩, ⟨45, true, (408083/1000000)⟩, ⟨39, true, (227669/500000)⟩, ⟨29, true, (333023/1000000)⟩, ⟨12, true, (17981/62500)⟩, ⟨49, true, (141093/200000)⟩, ⟨14, true, (141093/200000)⟩, ⟨124, true, (515111/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [46, 10, 56], ⟨17, false, (486251/1000000)⟩⟩, ⟨.polynomial 62, [31, 13, 54], ⟨58, true, (198871/500000)⟩⟩, ⟨.polynomial 2, [72, 70, 24], ⟨59, true, (206337/500000)⟩⟩, ⟨.polynomial 63, [21, 71, 28], ⟨89, true, (381807/1000000)⟩⟩, ⟨.polynomial 64, [15, 69, 64], ⟨235, true, (17227/50000)⟩⟩, ⟨.polynomial 65, [70, 29, 58], ⟨258, true, (337833/1000000)⟩⟩, ⟨.polynomial 66, [65, 61, 32], ⟨456, true, (149509/500000)⟩⟩, ⟨.polynomial 67, [63, 62, 21], ⟨146, true, (1053/3125)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (1053/3125)⟩, ⟨456, true, (149509/500000)⟩, ⟨258, true, (337833/1000000)⟩, ⟨235, true, (17227/50000)⟩, ⟨89, true, (381807/1000000)⟩, ⟨59, true, (206337/500000)⟩, ⟨58, true, (198871/500000)⟩, ⟨17, false, (486251/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 3, [83, 14, 12, 81, 55], ⟨24, true, (111361/500000)⟩⟩, ⟨.polynomial 83, [0, 42, 13, 26, 55], ⟨26, true, (98843/1000000)⟩⟩, ⟨.polynomial 7, [82, 78, 12, 80, 53], ⟨36, true, (69399/500000)⟩⟩, ⟨.polynomial 68, [17, 26, 21, 44, 10], ⟨46, true, (18823/100000)⟩⟩, ⟨.polynomial 69, [18, 80, 0, 81, 57], ⟨16, true, (99023/1000000)⟩⟩, ⟨.polynomial 70, [83, 9, 11, 81, 56], ⟨68, true, (109847/1000000)⟩⟩, ⟨.polynomial 12, [87, 72, 15, 76, 52], ⟨48, true, (34157/250000)⟩⟩, ⟨.polynomial 13, [21, 70, 3, 71, 15], ⟨47, true, (176027/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (176027/1000000)⟩, ⟨48, true, (34157/250000)⟩, ⟨68, true, (109847/1000000)⟩, ⟨16, true, (99023/1000000)⟩, ⟨46, true, (18823/100000)⟩, ⟨36, true, (69399/500000)⟩, ⟨26, true, (98843/1000000)⟩, ⟨24, true, (111361/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [0, 48, 21, 72, 62], ⟨479, true, (28829/250000)⟩⟩, ⟨.polynomial 15, [24, 72, 37, 73, 17], ⟨247, true, (15639/100000)⟩⟩, ⟨.polynomial 17, [24, 72, 87, 46, 62], ⟨149, true, (3809/31250)⟩⟩, ⟨.polynomial 19, [26, 71, 83, 0, 19], ⟨129, true, (125467/1000000)⟩⟩, ⟨.polynomial 20, [81, 72, 49, 74, 55], ⟨139, true, (136623/1000000)⟩⟩, ⟨.polynomial 26, [85, 26, 73, 12, 1, 9, 67], ⟨269, true, (73001/500000)⟩⟩, ⟨.polynomial 27, [50, 90, 14, 19, 15, 91, 67], ⟨156, true, (108241/500000)⟩⟩, ⟨.polynomial 73, [98, 44, 25, 88, 26, 83, 32], ⟨239, true, (265093/1000000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (265093/1000000)⟩, ⟨156, true, (108241/500000)⟩, ⟨269, true, (73001/500000)⟩, ⟨139, true, (136623/1000000)⟩, ⟨129, true, (125467/1000000)⟩, ⟨149, true, (3809/31250)⟩, ⟨247, true, (15639/100000)⟩, ⟨479, true, (28829/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 74, [15, 45, 29, 89, 27, 83, 63], ⟨57, true, (143393/1000000)⟩⟩, ⟨.polynomial 75, [99, 46, 21, 90, 28, 78, 34], ⟨289, true, (243883/1000000)⟩⟩, ⟨.polynomial 76, [32, 47, 7, 1, 95, 85, 71], ⟨157, true, (70481/500000)⟩⟩, ⟨.polynomial 35, [102, 4, 22, 14, 99, 91, 77], ⟨136, true, (150013/1000000)⟩⟩, ⟨.polynomial 77, [29, 80, 85, 15, 25, 20, 73], ⟨156, true, (110931/500000)⟩⟩, ⟨.polynomial 78, [19, 16, 93], ⟨12, true, (145433/500000)⟩⟩, ⟨.polynomial 38, [20, 98, 8], ⟨29, true, (67569/200000)⟩⟩, ⟨.polynomial 39, [20, 99, 58], ⟨39, true, (114403/250000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (114403/250000)⟩, ⟨29, true, (67569/200000)⟩, ⟨12, true, (145433/500000)⟩, ⟨156, true, (110931/500000)⟩, ⟨136, true, (150013/1000000)⟩, ⟨157, true, (70481/500000)⟩, ⟨289, true, (243883/1000000)⟩, ⟨57, true, (143393/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 84, [77, 29, 69], ⟨45, false, (84457/125000)⟩⟩, ⟨.polynomial 40, [79, 21, 20], ⟨146, false, (58217/125000)⟩⟩, ⟨.polynomial 41, [80, 18, 90], ⟨17, false, (241981/500000)⟩⟩, ⟨.polynomial 85, [41, 80, 71], ⟨149, false, (76573/200000)⟩⟩, ⟨.polynomial 80, [24, 81, 104], ⟨469, false, (5581/10000)⟩⟩, ⟨.polynomial 42, [107, 24, 8], ⟨15, true, (82777/200000)⟩⟩, ⟨.polynomial 44, [13, 50, 91], ⟨58, true, (39979/100000)⟩⟩, ⟨.polynomial 46, [25, 107, 64], ⟨89, true, (192487/500000)⟩⟩]
def state33 : List Endpoint := [⟨89, true, (192487/500000)⟩, ⟨58, true, (39979/100000)⟩, ⟨15, true, (82777/200000)⟩, ⟨469, false, (5581/10000)⟩, ⟨149, false, (76573/200000)⟩, ⟨17, false, (241981/500000)⟩, ⟨146, false, (58217/125000)⟩, ⟨45, false, (84457/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨89, true, (192487/500000)⟩, ⟨58, true, (39979/100000)⟩, ⟨15, true, (82777/200000)⟩, ⟨469, false, (5581/10000)⟩, ⟨149, false, (76573/200000)⟩, ⟨17, false, (241981/500000)⟩, ⟨146, false, (58217/125000)⟩, ⟨45, false, (84457/125000)⟩, ⟨39, true, (114403/250000)⟩, ⟨29, true, (67569/200000)⟩, ⟨12, true, (145433/500000)⟩, ⟨156, true, (110931/500000)⟩, ⟨136, true, (150013/1000000)⟩, ⟨157, true, (70481/500000)⟩, ⟨289, true, (243883/1000000)⟩, ⟨57, true, (143393/1000000)⟩, ⟨239, true, (265093/1000000)⟩, ⟨269, true, (73001/500000)⟩, ⟨139, true, (136623/1000000)⟩, ⟨129, true, (125467/1000000)⟩, ⟨149, true, (3809/31250)⟩, ⟨247, true, (15639/100000)⟩, ⟨479, true, (28829/250000)⟩, ⟨47, true, (176027/1000000)⟩, ⟨48, true, (34157/250000)⟩, ⟨16, true, (99023/1000000)⟩, ⟨46, true, (18823/100000)⟩, ⟨26, true, (98843/1000000)⟩, ⟨24, true, (111361/500000)⟩, ⟨146, true, (1053/3125)⟩, ⟨456, true, (149509/500000)⟩, ⟨258, true, (337833/1000000)⟩, ⟨235, true, (17227/50000)⟩, ⟨59, true, (206337/500000)⟩, ⟨49, true, (141093/200000)⟩, ⟨14, true, (141093/200000)⟩, ⟨124, true, (515111/1000000)⟩, ⟨579, false, (989/3125)⟩, ⟨679, true, (195163/1000000)⟩, ⟨167, true, (1887/12500)⟩, ⟨67, true, (21123/200000)⟩, ⟨17, true, (45821/125000)⟩, ⟨156, false, (92177/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 37, 45, 46, 47, 48, 53, 54, 55, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [21, 72, 66], ⟨245, true, (34239/100000)⟩⟩, ⟨.polynomial 86, [45, 5, 62], ⟨145, false, (107773/200000)⟩⟩, ⟨.polynomial 51, [64, 24, 40], ⟨469, true, (403479/1000000)⟩⟩, ⟨.polynomial 52, [35, 51], ⟨234, true, (14019/125000)⟩⟩, ⟨.polynomial 53, [34, 10], ⟨145, true, (32577/200000)⟩⟩, ⟨.polynomial 87, [7], ⟨13, true, (82777/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [62, 77, 31, 33, 14, 22, 24], ⟨369, true, (58713/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [63, 78, 32, 34, 22, 79, 20], ⟨567, true, (114751/1000000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (114751/1000000)⟩, ⟨369, true, (58713/250000)⟩, ⟨13, true, (82777/200000)⟩, ⟨145, true, (32577/200000)⟩, ⟨234, true, (14019/125000)⟩, ⟨469, true, (403479/1000000)⟩, ⟨145, false, (107773/200000)⟩, ⟨245, true, (34239/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [64, 79, 33, 35, 8, 22, 66], ⟨689, true, (47531/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [16, 75, 24, 32, 91, 5, 41], ⟨237, true, (162597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [17, 76, 25, 33, 91, 83, 41], ⟨278, true, (31357/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,2, false⟩, [64, 40, 36, 37, 39, 21], ⟨26, true, (101999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [65, 41, 37, 38, 92, 6], ⟨36, true, (140663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [66, 42, 38, 39, 46, 77, 74], ⟨569, true, (236053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [67, 77, 55, 37, 66, 90], ⟨79, false, (258857/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [68, 78, 56, 38, 49, 35], ⟨479, true, (14453/125000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (14453/125000)⟩, ⟨79, false, (258857/500000)⟩, ⟨569, true, (236053/1000000)⟩, ⟨36, true, (140663/1000000)⟩, ⟨26, true, (101999/1000000)⟩, ⟨278, true, (31357/200000)⟩, ⟨237, true, (162597/1000000)⟩, ⟨689, true, (47531/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [69, 79, 57, 39, 49, 80, 77], ⟨579, true, (66241/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [69, 14, 92, 43, 24, 61], ⟨456, false, (505109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [69, 29, 43, 95, 46, 17, 54], ⟨246, true, (281877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [69, 5, 94, 96, 20, 19], ⟨68, true, (55291/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [25, 59, 60, 45, 55, 43], ⟨46, true, (18997/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 5,9, true⟩, [6, 59, 96, 61, 71, 58], ⟨569, false, (115911/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [71, 89, 94, 12, 41, 40, 83], ⟨179, true, (102397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [71, 89, 95, 44, 33, 58, 25], ⟨17, true, (374629/1000000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (374629/1000000)⟩, ⟨179, true, (102397/1000000)⟩, ⟨569, false, (115911/250000)⟩, ⟨46, true, (18997/100000)⟩, ⟨68, true, (55291/500000)⟩, ⟨246, true, (281877/1000000)⟩, ⟨456, false, (505109/1000000)⟩, ⟨579, true, (66241/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [72, 90, 96, 45, 12, 3, 101], ⟨67, true, (53641/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [73, 91, 97, 46, 34, 59, 58], ⟨79, true, (404353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [74, 92, 98, 47, 97, 55, 37], ⟨167, true, (9693/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [75, 93, 99, 48, 44, 24, 13], ⟨679, true, (40223/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [10, 20, 90, 94, 52, 29, 8], ⟨78, true, (169747/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [35, 2, 91, 92, 64, 8], ⟨47, true, (178803/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [36, 3, 92, 93, 37, 32, 107], ⟨57, false, (76151/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, true⟩, [37, 4, 93, 94, 29, 73], ⟨157, false, (415691/1000000)⟩⟩]
def state37 : List Endpoint := [⟨157, false, (415691/1000000)⟩, ⟨57, false, (76151/250000)⟩, ⟨47, true, (178803/1000000)⟩, ⟨78, true, (169747/1000000)⟩, ⟨679, true, (40223/200000)⟩, ⟨167, true, (9693/62500)⟩, ⟨79, true, (404353/1000000)⟩, ⟨67, true, (53641/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨157, false, (415691/1000000)⟩, ⟨57, false, (76151/250000)⟩, ⟨47, true, (178803/1000000)⟩, ⟨78, true, (169747/1000000)⟩, ⟨679, true, (40223/200000)⟩, ⟨167, true, (9693/62500)⟩, ⟨79, true, (404353/1000000)⟩, ⟨67, true, (53641/500000)⟩, ⟨17, true, (374629/1000000)⟩, ⟨179, true, (102397/1000000)⟩, ⟨569, false, (115911/250000)⟩, ⟨46, true, (18997/100000)⟩, ⟨68, true, (55291/500000)⟩, ⟨246, true, (281877/1000000)⟩, ⟨579, true, (66241/500000)⟩, ⟨479, true, (14453/125000)⟩, ⟨79, false, (258857/500000)⟩, ⟨569, true, (236053/1000000)⟩, ⟨36, true, (140663/1000000)⟩, ⟨26, true, (101999/1000000)⟩, ⟨278, true, (31357/200000)⟩, ⟨237, true, (162597/1000000)⟩, ⟨689, true, (47531/250000)⟩, ⟨567, true, (114751/1000000)⟩, ⟨369, true, (58713/250000)⟩, ⟨13, true, (82777/200000)⟩, ⟨145, true, (32577/200000)⟩, ⟨469, false, (5581/10000)⟩, ⟨146, false, (58217/125000)⟩, ⟨45, false, (84457/125000)⟩, ⟨39, true, (114403/250000)⟩, ⟨29, true, (67569/200000)⟩, ⟨136, true, (150013/1000000)⟩, ⟨157, true, (70481/500000)⟩, ⟨57, true, (143393/1000000)⟩, ⟨269, true, (73001/500000)⟩, ⟨16, true, (99023/1000000)⟩, ⟨24, true, (111361/500000)⟩, ⟨14, true, (141093/200000)⟩, ⟨156, false, (92177/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 35, 38, 39, 40, 41, 44, 45, 47, 49, 57, 60, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [28, 5, 59, 60, 27, 56], ⟨679, false, (316643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [28, 5, 16, 60, 38, 20, 32], ⟨27, true, (92401/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [29, 6, 17, 61, 79, 20, 32], ⟨37, true, (24473/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [30, 7, 18, 62, 44, 13], ⟨579, false, (77259/250000)⟩⟩, ⟨.polynomial 56, [42, 57], ⟨124, true, (516493/1000000)⟩⟩, ⟨.polynomial 57, [12, 64], ⟨14, true, (176783/250000)⟩⟩, ⟨.polynomial 58, [13, 65], ⟨49, true, (176783/250000)⟩⟩, ⟨.polynomial 81, [26, 43, 75], ⟨12, true, (147011/500000)⟩⟩]
def state38 : List Endpoint := [⟨12, true, (147011/500000)⟩, ⟨49, true, (176783/250000)⟩, ⟨14, true, (176783/250000)⟩, ⟨124, true, (516493/1000000)⟩, ⟨579, false, (77259/250000)⟩, ⟨37, true, (24473/100000)⟩, ⟨27, true, (92401/500000)⟩, ⟨679, false, (316643/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [27, 80, 43], ⟨29, true, (341001/1000000)⟩⟩, ⟨.polynomial 59, [27, 81, 33], ⟨39, true, (93703/200000)⟩⟩, ⟨.polynomial 60, [12, 44, 73], ⟨45, true, (103799/250000)⟩⟩, ⟨.polynomial 0, [61, 22, 47], ⟨146, false, (115999/250000)⟩⟩, ⟨.polynomial 61, [62, 20, 72], ⟨47, false, (3567/12500)⟩⟩, ⟨.polynomial 61, [63, 15, 73], ⟨17, false, (240593/500000)⟩⟩, ⟨.polynomial 62, [48, 17, 71], ⟨58, true, (20307/50000)⟩⟩, ⟨.polynomial 2, [89, 87, 32], ⟨59, true, (422053/1000000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (422053/1000000)⟩, ⟨58, true, (20307/50000)⟩, ⟨17, false, (240593/500000)⟩, ⟨47, false, (3567/12500)⟩, ⟨146, false, (115999/250000)⟩, ⟨45, true, (103799/250000)⟩, ⟨39, true, (93703/200000)⟩, ⟨29, true, (341001/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [28, 88, 38], ⟨89, true, (196853/500000)⟩⟩, ⟨.polynomial 64, [38, 86, 81], ⟨235, true, (348597/1000000)⟩⟩, ⟨.polynomial 65, [87, 38, 75], ⟨258, true, (68557/200000)⟩⟩, ⟨.polynomial 66, [82, 78, 42], ⟨456, true, (300751/1000000)⟩⟩, ⟨.polynomial 67, [80, 79, 25], ⟨146, true, (10659/31250)⟩⟩, ⟨.polynomial 3, [100, 15, 13, 98, 72], ⟨24, true, (225669/1000000)⟩⟩, ⟨.polynomial 88, [20, 94, 13, 29, 38], ⟨26, true, (5193/50000)⟩⟩, ⟨.polynomial 89, [48, 30, 20, 59, 9], ⟨36, true, (142639/1000000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (142639/1000000)⟩, ⟨26, true, (5193/50000)⟩, ⟨24, true, (225669/1000000)⟩, ⟨146, true, (10659/31250)⟩, ⟨456, true, (300751/1000000)⟩, ⟨258, true, (68557/200000)⟩, ⟨235, true, (348597/1000000)⟩, ⟨89, true, (196853/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [18, 31, 26, 60, 10], ⟨46, true, (194453/1000000)⟩⟩, ⟨.polynomial 69, [19, 97, 0, 98, 74], ⟨16, true, (49949/500000)⟩⟩, ⟨.polynomial 70, [100, 9, 11, 98, 73], ⟨68, true, (112707/1000000)⟩⟩, ⟨.polynomial 12, [104, 89, 16, 93, 69], ⟨48, true, (27607/200000)⟩⟩, ⟨.polynomial 13, [22, 87, 3, 88, 16], ⟨47, true, (180707/1000000)⟩⟩, ⟨.polynomial 15, [24, 88, 42, 89, 17], ⟨247, true, (160019/1000000)⟩⟩, ⟨.polynomial 17, [24, 88, 103, 56, 78], ⟨149, true, (24519/200000)⟩⟩, ⟨.polynomial 19, [26, 87, 99, 0, 19], ⟨129, true, (64047/500000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (64047/500000)⟩, ⟨149, true, (24519/200000)⟩, ⟨247, true, (160019/1000000)⟩, ⟨47, true, (180707/1000000)⟩, ⟨48, true, (27607/200000)⟩, ⟨68, true, (112707/1000000)⟩, ⟨16, true, (49949/500000)⟩, ⟨46, true, (194453/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 20, [97, 88, 64, 90, 71], ⟨139, true, (2743/20000)⟩⟩, ⟨.polynomial 71, [41, 92, 40, 93, 20], ⟨167, true, (2454/15625)⟩⟩, ⟨.polynomial 90, [5, 43, 40, 94, 20], ⟨479, true, (29151/250000)⟩⟩, ⟨.polynomial 23, [17, 6, 99, 13, 104, 112, 64], ⟨237, true, (163233/1000000)⟩⟩, ⟨.polynomial 26, [104, 29, 92, 14, 4, 11, 86], ⟨269, true, (148287/1000000)⟩⟩, ⟨.polynomial 27, [63, 109, 16, 21, 17, 110, 86], ⟨156, true, (111443/500000)⟩⟩, ⟨.polynomial 91, [117, 71, 63, 107, 30, 102, 39], ⟨123, true, (259171/1000000)⟩⟩, ⟨.polynomial 73, [118, 53, 29, 108, 30, 103, 40], ⟨239, true, (57521/200000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (57521/200000)⟩, ⟨123, true, (259171/1000000)⟩, ⟨156, true, (111443/500000)⟩, ⟨269, true, (148287/1000000)⟩, ⟨237, true, (163233/1000000)⟩, ⟨479, true, (29151/250000)⟩, ⟨167, true, (2454/15625)⟩, ⟨139, true, (2743/20000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨239, true, (57521/200000)⟩, ⟨123, true, (259171/1000000)⟩, ⟨156, true, (111443/500000)⟩, ⟨269, true, (148287/1000000)⟩, ⟨237, true, (163233/1000000)⟩, ⟨479, true, (29151/250000)⟩, ⟨167, true, (2454/15625)⟩, ⟨139, true, (2743/20000)⟩, ⟨129, true, (64047/500000)⟩, ⟨149, true, (24519/200000)⟩, ⟨247, true, (160019/1000000)⟩, ⟨47, true, (180707/1000000)⟩, ⟨48, true, (27607/200000)⟩, ⟨68, true, (112707/1000000)⟩, ⟨16, true, (49949/500000)⟩, ⟨46, true, (194453/1000000)⟩, ⟨36, true, (142639/1000000)⟩, ⟨26, true, (5193/50000)⟩, ⟨24, true, (225669/1000000)⟩, ⟨146, true, (10659/31250)⟩, ⟨456, true, (300751/1000000)⟩, ⟨258, true, (68557/200000)⟩, ⟨235, true, (348597/1000000)⟩, ⟨89, true, (196853/500000)⟩, ⟨59, true, (422053/1000000)⟩, ⟨45, true, (103799/250000)⟩, ⟨29, true, (341001/1000000)⟩, ⟨49, true, (176783/250000)⟩, ⟨14, true, (176783/250000)⟩, ⟨124, true, (516493/1000000)⟩, ⟨579, false, (77259/250000)⟩, ⟨679, false, (316643/1000000)⟩, ⟨157, false, (415691/1000000)⟩, ⟨57, false, (76151/250000)⟩, ⟨78, true, (169747/1000000)⟩, ⟨679, true, (40223/200000)⟩, ⟨67, true, (53641/500000)⟩, ⟨17, true, (374629/1000000)⟩, ⟨579, true, (66241/500000)⟩, ⟨689, true, (47531/250000)⟩, ⟨369, true, (58713/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 31, 33, 34, 35, 36, 39, 40, 41, 43, 44, 47, 48, 54, 62, 64, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [18, 38, 27, 69, 26, 63, 44], ⟨57, true, (145321/1000000)⟩⟩, ⟨.polynomial 75, [79, 39, 24, 70, 27, 58, 34], ⟨289, true, (52953/200000)⟩⟩, ⟨.polynomial 76, [30, 40, 11, 1, 75, 65, 51], ⟨157, true, (71573/500000)⟩⟩, ⟨.polynomial 35, [82, 5, 25, 17, 79, 71, 57], ⟨136, true, (151901/1000000)⟩⟩, ⟨.polynomial 77, [29, 60, 65, 18, 28, 23, 53], ⟨156, true, (57147/250000)⟩⟩, ⟨.polynomial 92, [58, 33, 50], ⟨24, false, (602769/1000000)⟩⟩, ⟨.polynomial 78, [23, 20, 74], ⟨12, true, (148379/500000)⟩⟩, ⟨.polynomial 38, [24, 79, 10], ⟨29, true, (345147/1000000)⟩⟩]
def state43 : List Endpoint := [⟨29, true, (345147/1000000)⟩, ⟨12, true, (148379/500000)⟩, ⟨24, false, (602769/1000000)⟩, ⟨156, true, (57147/250000)⟩, ⟨136, true, (151901/1000000)⟩, ⟨157, true, (71573/500000)⟩, ⟨289, true, (52953/200000)⟩, ⟨57, true, (145321/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 39, [24, 80, 48], ⟨39, true, (470491/1000000)⟩⟩, ⟨.polynomial 84, [58, 33, 51], ⟨45, false, (666277/1000000)⟩⟩, ⟨.polynomial 40, [60, 25, 24], ⟨146, false, (229319/500000)⟩⟩, ⟨.polynomial 41, [61, 22, 71], ⟨17, false, (239641/500000)⟩⟩, ⟨.polynomial 85, [40, 61, 53], ⟨149, false, (190599/500000)⟩⟩, ⟨.polynomial 80, [28, 62, 85], ⟨469, false, (551877/1000000)⟩⟩, ⟨.polynomial 42, [88, 28, 9], ⟨15, true, (210743/500000)⟩⟩, ⟨.polynomial 44, [14, 49, 72], ⟨58, true, (102017/250000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (102017/250000)⟩, ⟨15, true, (210743/500000)⟩, ⟨469, false, (551877/1000000)⟩, ⟨149, false, (190599/500000)⟩, ⟨17, false, (239641/500000)⟩, ⟨146, false, (229319/500000)⟩, ⟨45, false, (666277/1000000)⟩, ⟨39, true, (470491/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [29, 88, 55], ⟨89, true, (395831/1000000)⟩⟩, ⟨.polynomial 47, [21, 86, 81], ⟨235, true, (349233/1000000)⟩⟩, ⟨.polynomial 48, [28, 87, 81], ⟨245, true, (346019/1000000)⟩⟩, ⟨.polynomial 86, [61, 6, 77], ⟨145, false, (268599/500000)⟩⟩, ⟨.polynomial 50, [80, 79, 26], ⟨146, true, (21441/62500)⟩⟩, ⟨.polynomial 51, [80, 26, 56], ⟨469, true, (410719/1000000)⟩⟩, ⟨.polynomial 52, [4, 68], ⟨234, true, (113679/1000000)⟩⟩, ⟨.polynomial 93, [54, 53], ⟨569, false, (453701/1000000)⟩⟩]
def state45 : List Endpoint := [⟨569, false, (453701/1000000)⟩, ⟨234, true, (113679/1000000)⟩, ⟨469, true, (410719/1000000)⟩, ⟨146, true, (21441/62500)⟩, ⟨145, false, (268599/500000)⟩, ⟨245, true, (346019/1000000)⟩, ⟨235, true, (349233/1000000)⟩, ⟨89, true, (395831/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [44, 13], ⟨145, true, (41479/250000)⟩⟩, ⟨.polynomial 87, [10], ⟨13, true, (210743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [79, 94, 40, 43, 17, 26, 33], ⟨369, true, (243357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [80, 95, 41, 44, 26, 96, 24], ⟨567, true, (116243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [81, 96, 42, 45, 11, 26, 83], ⟨689, true, (49393/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [19, 92, 28, 40, 108, 6, 11], ⟨237, true, (33401/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [20, 93, 29, 41, 108, 100, 51], ⟨278, true, (80373/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,2, false⟩, [81, 10, 45, 46, 49, 24], ⟨26, true, (53287/500000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (53287/500000)⟩, ⟨278, true, (80373/500000)⟩, ⟨237, true, (33401/200000)⟩, ⟨689, true, (49393/250000)⟩, ⟨567, true, (116243/1000000)⟩, ⟨369, true, (243357/1000000)⟩, ⟨13, true, (210743/500000)⟩, ⟨145, true, (41479/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [82, 11, 46, 47, 109, 6], ⟨36, true, (18297/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, true⟩, [83, 12, 47, 48, 84, 100], ⟨136, false, (343377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [84, 13, 48, 49, 58, 95, 92], ⟨569, true, (121457/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [85, 95, 72, 46, 29, 88], ⟨27, false, (243839/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [86, 96, 73, 47, 85, 109], ⟨79, false, (6399/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [87, 97, 74, 48, 64, 46], ⟨479, true, (116757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [88, 98, 75, 49, 62, 99, 96], ⟨579, true, (3341/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [88, 17, 111, 54, 29, 81], ⟨456, false, (495779/1000000)⟩⟩]
def state47 : List Endpoint := [⟨456, false, (495779/1000000)⟩, ⟨579, true, (3341/25000)⟩, ⟨479, true, (116757/1000000)⟩, ⟨79, false, (6399/12500)⟩, ⟨27, false, (243839/500000)⟩, ⟨569, true, (121457/500000)⟩, ⟨136, false, (343377/1000000)⟩, ⟨36, true, (18297/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [88, 35, 54, 114, 58, 21, 69], ⟨246, true, (56973/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [29, 47, 77, 55, 69, 52], ⟨46, true, (48987/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [5, 77, 114, 78, 76, 25], ⟨68, true, (113791/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 5,1, true⟩, [6, 78, 115, 79, 91, 75, 101], ⟨156, false, (228903/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [91, 108, 113, 14, 52, 51, 102], ⟨179, true, (102787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [91, 108, 114, 55, 38, 73, 30], ⟨17, true, (76199/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [92, 109, 115, 56, 14, 4, 120], ⟨67, true, (21741/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [93, 110, 116, 57, 39, 74, 71], ⟨79, true, (411771/1000000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (411771/1000000)⟩, ⟨67, true, (21741/200000)⟩, ⟨17, true, (76199/200000)⟩, ⟨179, true, (102787/1000000)⟩, ⟨156, false, (228903/500000)⟩, ⟨68, true, (113791/1000000)⟩, ⟨46, true, (48987/250000)⟩, ⟨246, true, (56973/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨79, true, (411771/1000000)⟩, ⟨67, true, (21741/200000)⟩, ⟨17, true, (76199/200000)⟩, ⟨179, true, (102787/1000000)⟩, ⟨156, false, (228903/500000)⟩, ⟨68, true, (113791/1000000)⟩, ⟨46, true, (48987/250000)⟩, ⟨246, true, (56973/200000)⟩, ⟨456, false, (495779/1000000)⟩, ⟨579, true, (3341/25000)⟩, ⟨479, true, (116757/1000000)⟩, ⟨79, false, (6399/12500)⟩, ⟨27, false, (243839/500000)⟩, ⟨569, true, (121457/500000)⟩, ⟨136, false, (343377/1000000)⟩, ⟨36, true, (18297/125000)⟩, ⟨26, true, (53287/500000)⟩, ⟨278, true, (80373/500000)⟩, ⟨237, true, (33401/200000)⟩, ⟨689, true, (49393/250000)⟩, ⟨567, true, (116243/1000000)⟩, ⟨369, true, (243357/1000000)⟩, ⟨13, true, (210743/500000)⟩, ⟨145, true, (41479/250000)⟩, ⟨569, false, (453701/1000000)⟩, ⟨469, true, (410719/1000000)⟩, ⟨146, true, (21441/62500)⟩, ⟨145, false, (268599/500000)⟩, ⟨58, true, (102017/250000)⟩, ⟨15, true, (210743/500000)⟩, ⟨469, false, (551877/1000000)⟩, ⟨146, false, (229319/500000)⟩, ⟨45, false, (666277/1000000)⟩, ⟨39, true, (470491/1000000)⟩, ⟨29, true, (345147/1000000)⟩, ⟨156, true, (57147/250000)⟩, ⟨136, true, (151901/1000000)⟩, ⟨157, true, (71573/500000)⟩, ⟨57, true, (145321/1000000)⟩, ⟨123, true, (259171/1000000)⟩, ⟨269, true, (148287/1000000)⟩, ⟨247, true, (160019/1000000)⟩, ⟨48, true, (27607/200000)⟩, ⟨16, true, (49949/500000)⟩, ⟨24, true, (225669/1000000)⟩, ⟨456, true, (300751/1000000)⟩, ⟨14, true, (176783/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 34, 37, 38, 39, 40, 43, 44, 45, 47, 49, 51, 58, 60, 62, 66, 68, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [52, 69, 75, 41, 74, 26, 35], ⟨167, true, (158147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 70, 76, 42, 41, 26, 14], ⟨679, true, (205603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [10, 22, 67, 71, 44, 30, 7], ⟨78, true, (43669/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [34, 2, 68, 69, 49, 9], ⟨47, true, (183121/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [35, 3, 69, 70, 36, 33, 84], ⟨57, false, (58349/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [36, 4, 70, 71, 28, 50], ⟨457, true, (23657/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, true⟩, [37, 5, 71, 72, 33, 10], ⟨157, false, (41217/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [38, 6, 72, 73, 37, 69], ⟨679, false, (309207/1000000)⟩⟩]
def state49 : List Endpoint := [⟨679, false, (309207/1000000)⟩, ⟨157, false, (41217/100000)⟩, ⟨457, true, (23657/250000)⟩, ⟨57, false, (58349/200000)⟩, ⟨47, true, (183121/1000000)⟩, ⟨78, true, (43669/250000)⟩, ⟨679, true, (205603/1000000)⟩, ⟨167, true, (158147/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [38, 6, 18, 73, 52, 24, 42], ⟨27, true, (95573/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [39, 7, 19, 74, 92, 24, 42], ⟨37, true, (251853/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [40, 8, 20, 75, 58, 34], ⟨579, false, (37623/125000)⟩⟩, ⟨.polynomial 56, [57, 70], ⟨124, true, (517713/1000000)⟩⟩, ⟨.polynomial 57, [13, 77], ⟨14, true, (141711/200000)⟩⟩, ⟨.polynomial 81, [29, 56, 87], ⟨12, true, (18717/62500)⟩⟩, ⟨.polynomial 82, [30, 92, 54], ⟨29, true, (347861/1000000)⟩⟩, ⟨.polynomial 59, [30, 93, 36], ⟨39, true, (482733/1000000)⟩⟩]
def state50 : List Endpoint := [⟨39, true, (482733/1000000)⟩, ⟨29, true, (347861/1000000)⟩, ⟨12, true, (18717/62500)⟩, ⟨14, true, (141711/200000)⟩, ⟨124, true, (517713/1000000)⟩, ⟨579, false, (37623/125000)⟩, ⟨37, true, (251853/1000000)⟩, ⟨27, true, (95573/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [12, 54, 10], ⟨45, true, (42307/100000)⟩⟩, ⟨.polynomial 0, [73, 23, 60], ⟨146, false, (457143/1000000)⟩⟩, ⟨.polynomial 61, [74, 20, 84], ⟨47, false, (139497/500000)⟩⟩, ⟨.polynomial 61, [75, 15, 85], ⟨17, false, (119217/250000)⟩⟩, ⟨.polynomial 94, [16, 20, 30], ⟨49, true, (711649/1000000)⟩⟩, ⟨.polynomial 62, [59, 18, 84], ⟨58, true, (412997/1000000)⟩⟩, ⟨.polynomial 2, [102, 100, 35], ⟨59, true, (214457/500000)⟩⟩, ⟨.polynomial 63, [28, 101, 42], ⟨89, true, (404363/1000000)⟩⟩]
def state51 : List Endpoint := [⟨89, true, (404363/1000000)⟩, ⟨59, true, (214457/500000)⟩, ⟨58, true, (412997/1000000)⟩, ⟨49, true, (711649/1000000)⟩, ⟨17, false, (119217/250000)⟩, ⟨47, false, (139497/500000)⟩, ⟨146, false, (457143/1000000)⟩, ⟨45, true, (42307/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 64, [42, 99, 94], ⟨235, true, (70601/200000)⟩⟩, ⟨.polynomial 65, [100, 42, 88], ⟨258, true, (173373/500000)⟩⟩, ⟨.polynomial 66, [20, 91, 46], ⟨456, true, (303871/1000000)⟩⟩, ⟨.polynomial 67, [93, 92, 26], ⟨146, true, (344147/1000000)⟩⟩, ⟨.polynomial 3, [113, 15, 14, 111, 85], ⟨24, true, (45641/200000)⟩⟩, ⟨.polynomial 4, [114, 58, 15, 111, 86], ⟨25, true, (299731/1000000)⟩⟩, ⟨.polynomial 88, [21, 108, 15, 31, 41], ⟨26, true, (6787/62500)⟩⟩, ⟨.polynomial 89, [53, 32, 21, 74, 11], ⟨36, true, (3721/25000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (3721/25000)⟩, ⟨26, true, (6787/62500)⟩, ⟨25, true, (299731/1000000)⟩, ⟨24, true, (45641/200000)⟩, ⟨146, true, (344147/1000000)⟩, ⟨456, true, (303871/1000000)⟩, ⟨258, true, (173373/500000)⟩, ⟨235, true, (70601/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 68, [19, 33, 28, 75, 12], ⟨46, true, (199881/1000000)⟩⟩, ⟨.polynomial 69, [20, 111, 0, 112, 88], ⟨16, true, (100657/1000000)⟩⟩, ⟨.polynomial 95, [35, 10, 112, 31, 45], ⟨68, true, (58799/500000)⟩⟩, ⟨.polynomial 12, [118, 103, 18, 107, 84], ⟨48, true, (17449/125000)⟩⟩, ⟨.polynomial 13, [23, 101, 3, 102, 18], ⟨47, true, (184809/1000000)⟩⟩, ⟨.polynomial 15, [25, 102, 44, 103, 19], ⟨247, true, (81637/500000)⟩⟩, ⟨.polynomial 96, [61, 103, 11, 104, 20], ⟨457, true, (23893/250000)⟩⟩, ⟨.polynomial 97, [25, 110, 68, 78, 96], ⟨125, true, (101463/250000)⟩⟩]
def state53 : List Endpoint := [⟨125, true, (101463/250000)⟩, ⟨457, true, (23893/250000)⟩, ⟨247, true, (81637/500000)⟩, ⟨47, true, (184809/1000000)⟩, ⟨48, true, (17449/125000)⟩, ⟨68, true, (58799/500000)⟩, ⟨16, true, (100657/1000000)⟩, ⟨46, true, (199881/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨125, true, (101463/250000)⟩, ⟨457, true, (23893/250000)⟩, ⟨247, true, (81637/500000)⟩, ⟨47, true, (184809/1000000)⟩, ⟨48, true, (17449/125000)⟩, ⟨68, true, (58799/500000)⟩, ⟨16, true, (100657/1000000)⟩, ⟨46, true, (199881/1000000)⟩, ⟨36, true, (3721/25000)⟩, ⟨26, true, (6787/62500)⟩, ⟨25, true, (299731/1000000)⟩, ⟨24, true, (45641/200000)⟩, ⟨146, true, (344147/1000000)⟩, ⟨258, true, (173373/500000)⟩, ⟨235, true, (70601/200000)⟩, ⟨89, true, (404363/1000000)⟩, ⟨59, true, (214457/500000)⟩, ⟨58, true, (412997/1000000)⟩, ⟨49, true, (711649/1000000)⟩, ⟨17, false, (119217/250000)⟩, ⟨47, false, (139497/500000)⟩, ⟨146, false, (457143/1000000)⟩, ⟨45, true, (42307/100000)⟩, ⟨39, true, (482733/1000000)⟩, ⟨29, true, (347861/1000000)⟩, ⟨12, true, (18717/62500)⟩, ⟨14, true, (141711/200000)⟩, ⟨124, true, (517713/1000000)⟩, ⟨579, false, (37623/125000)⟩, ⟨679, false, (309207/1000000)⟩, ⟨157, false, (41217/100000)⟩, ⟨57, false, (58349/200000)⟩, ⟨78, true, (43669/250000)⟩, ⟨679, true, (205603/1000000)⟩, ⟨79, true, (411771/1000000)⟩, ⟨67, true, (21741/200000)⟩, ⟨17, true, (76199/200000)⟩, ⟨179, true, (102787/1000000)⟩, ⟨156, false, (228903/500000)⟩, ⟨579, true, (3341/25000)⟩, ⟨27, false, (243839/500000)⟩, ⟨136, false, (343377/1000000)⟩, ⟨689, true, (49393/250000)⟩, ⟨567, true, (116243/1000000)⟩, ⟨369, true, (243357/1000000)⟩, ⟨13, true, (210743/500000)⟩, ⟨145, true, (41479/250000)⟩, ⟨15, true, (210743/500000)⟩, ⟨45, false, (666277/1000000)⟩, ⟨156, true, (57147/250000)⟩, ⟨136, true, (151901/1000000)⟩, ⟨157, true, (71573/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 49, 52, 54, 59, 60, 61, 62, 63, 69, 72, 75, 76, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 17, [26, 69, 83, 46, 59], ⟨149, true, (61611/500000)⟩⟩, ⟨.polynomial 19, [28, 68, 79, 0, 22], ⟨129, true, (13039/100000)⟩⟩, ⟨.polynomial 20, [77, 69, 52, 71, 40], ⟨139, true, (17307/125000)⟩⟩, ⟨.polynomial 71, [39, 73, 38, 74, 23], ⟨167, true, (40809/250000)⟩⟩, ⟨.polynomial 90, [7, 41, 38, 75, 23], ⟨479, true, (120139/1000000)⟩⟩, ⟨.polynomial 23, [19, 8, 79, 16, 84, 92, 53], ⟨237, true, (84627/500000)⟩⟩, ⟨.polynomial 24, [6, 9, 57, 17, 85, 32, 54], ⟨127, true, (260503/1000000)⟩⟩, ⟨.polynomial 26, [85, 25, 74, 18, 5, 14, 68], ⟨269, true, (150691/1000000)⟩⟩]
def state54 : List Endpoint := [⟨269, true, (150691/1000000)⟩, ⟨127, true, (260503/1000000)⟩, ⟨237, true, (84627/500000)⟩, ⟨479, true, (120139/1000000)⟩, ⟨167, true, (40809/250000)⟩, ⟨139, true, (17307/125000)⟩, ⟨129, true, (13039/100000)⟩, ⟨149, true, (61611/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 98, [34, 87, 79, 18, 11, 8, 27], ⟨245, true, (14157/40000)⟩⟩, ⟨.polynomial 99, [84, 97, 56, 90, 54, 22, 72], ⟨128, true, (16729/62500)⟩⟩, ⟨.polynomial 91, [99, 61, 55, 89, 35, 84, 41], ⟨123, true, (275451/1000000)⟩⟩, ⟨.polynomial 73, [100, 50, 34, 90, 35, 85, 42], ⟨239, true, (30737/100000)⟩⟩, ⟨.polynomial 74, [23, 51, 30, 91, 36, 13, 67], ⟨57, true, (74117/500000)⟩⟩, ⟨.polynomial 75, [101, 52, 28, 92, 37, 81, 44], ⟨289, true, (70597/250000)⟩⟩, ⟨.polynomial 76, [40, 53, 13, 1, 97, 15, 74], ⟨157, true, (145169/1000000)⟩⟩, ⟨.polynomial 35, [104, 64, 29, 21, 101, 93, 56], ⟨25, true, (61769/200000)⟩⟩]
def state55 : List Endpoint := [⟨25, true, (61769/200000)⟩, ⟨157, true, (145169/1000000)⟩, ⟨289, true, (70597/250000)⟩, ⟨57, true, (74117/500000)⟩, ⟨239, true, (30737/100000)⟩, ⟨123, true, (275451/1000000)⟩, ⟨128, true, (16729/62500)⟩, ⟨245, true, (14157/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [29, 22, 33, 94, 104, 65, 81], ⟨168, true, (137057/1000000)⟩⟩, ⟨.polynomial 77, [39, 84, 89, 23, 33, 29, 77], ⟨156, true, (29237/125000)⟩⟩, ⟨.polynomial 92, [82, 44, 74], ⟨24, false, (300673/500000)⟩⟩, ⟨.polynomial 101, [59, 50, 98], ⟨25, false, (686423/1000000)⟩⟩, ⟨.polynomial 78, [29, 26, 98], ⟨12, true, (302249/1000000)⟩⟩, ⟨.polynomial 38, [30, 103, 13], ⟨29, true, (352283/1000000)⟩⟩, ⟨.polynomial 39, [30, 104, 66], ⟨39, true, (485197/1000000)⟩⟩, ⟨.polynomial 84, [83, 39, 76], ⟨45, false, (82427/125000)⟩⟩]
def state56 : List Endpoint := [⟨45, false, (82427/125000)⟩, ⟨39, true, (485197/1000000)⟩, ⟨29, true, (352283/1000000)⟩, ⟨12, true, (302249/1000000)⟩, ⟨25, false, (686423/1000000)⟩, ⟨24, false, (300673/500000)⟩, ⟨156, true, (29237/125000)⟩, ⟨168, true, (137057/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 40, [85, 31, 30], ⟨146, false, (452451/1000000)⟩⟩, ⟨.polynomial 41, [86, 28, 96], ⟨17, false, (23759/50000)⟩⟩, ⟨.polynomial 85, [52, 86, 78], ⟨149, false, (15191/40000)⟩⟩, ⟨.polynomial 80, [34, 87, 109], ⟨469, false, (546449/1000000)⟩⟩, ⟨.polynomial 102, [31, 62, 23], ⟨49, true, (716719/1000000)⟩⟩, ⟨.polynomial 42, [113, 35, 11], ⟨15, true, (427553/1000000)⟩⟩, ⟨.polynomial 44, [17, 62, 98], ⟨58, true, (41591/100000)⟩⟩, ⟨.polynomial 45, [37, 5, 66], ⟨167, false, (132909/500000)⟩⟩]
def state57 : List Endpoint := [⟨167, false, (132909/500000)⟩, ⟨58, true, (41591/100000)⟩, ⟨15, true, (427553/1000000)⟩, ⟨49, true, (716719/1000000)⟩, ⟨469, false, (546449/1000000)⟩, ⟨149, false, (15191/40000)⟩, ⟨17, false, (23759/50000)⟩, ⟨146, false, (452451/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨167, false, (132909/500000)⟩, ⟨58, true, (41591/100000)⟩, ⟨15, true, (427553/1000000)⟩, ⟨49, true, (716719/1000000)⟩, ⟨469, false, (546449/1000000)⟩, ⟨149, false, (15191/40000)⟩, ⟨17, false, (23759/50000)⟩, ⟨146, false, (452451/1000000)⟩, ⟨45, false, (82427/125000)⟩, ⟨39, true, (485197/1000000)⟩, ⟨29, true, (352283/1000000)⟩, ⟨12, true, (302249/1000000)⟩, ⟨25, false, (686423/1000000)⟩, ⟨24, false, (300673/500000)⟩, ⟨156, true, (29237/125000)⟩, ⟨168, true, (137057/1000000)⟩, ⟨25, true, (61769/200000)⟩, ⟨157, true, (145169/1000000)⟩, ⟨289, true, (70597/250000)⟩, ⟨57, true, (74117/500000)⟩, ⟨239, true, (30737/100000)⟩, ⟨123, true, (275451/1000000)⟩, ⟨128, true, (16729/62500)⟩, ⟨245, true, (14157/40000)⟩, ⟨269, true, (150691/1000000)⟩, ⟨127, true, (260503/1000000)⟩, ⟨237, true, (84627/500000)⟩, ⟨479, true, (120139/1000000)⟩, ⟨167, true, (40809/250000)⟩, ⟨139, true, (17307/125000)⟩, ⟨129, true, (13039/100000)⟩, ⟨457, true, (23893/250000)⟩, ⟨247, true, (81637/500000)⟩, ⟨47, true, (184809/1000000)⟩, ⟨48, true, (17449/125000)⟩, ⟨68, true, (58799/500000)⟩, ⟨16, true, (100657/1000000)⟩, ⟨46, true, (199881/1000000)⟩, ⟨26, true, (6787/62500)⟩, ⟨24, true, (45641/200000)⟩, ⟨258, true, (173373/500000)⟩, ⟨59, true, (214457/500000)⟩, ⟨14, true, (141711/200000)⟩, ⟨124, true, (517713/1000000)⟩, ⟨579, false, (37623/125000)⟩, ⟨679, false, (309207/1000000)⟩, ⟨157, false, (41217/100000)⟩, ⟨78, true, (43669/250000)⟩, ⟨679, true, (205603/1000000)⟩, ⟨67, true, (21741/200000)⟩, ⟨17, true, (76199/200000)⟩, ⟨689, true, (49393/250000)⟩, ⟨567, true, (116243/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 48, 58, 59, 60, 61, 62, 64, 65, 67, 68, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 103, [36, 35, 15], ⟨18, true, (22207/62500)⟩⟩, ⟨.polynomial 46, [36, 83, 52], ⟨89, true, (40817/100000)⟩⟩, ⟨.polynomial 47, [28, 81, 76], ⟨235, true, (177627/500000)⟩⟩, ⟨.polynomial 86, [57, 8, 72], ⟨145, false, (21431/40000)⟩⟩, ⟨.polynomial 104, [35, 74, 56], ⟨456, true, (60963/200000)⟩⟩, ⟨.polynomial 50, [76, 75, 33], ⟨146, true, (87309/250000)⟩⟩, ⟨.polynomial 51, [76, 33, 54], ⟨469, true, (209371/500000)⟩⟩, ⟨.polynomial 52, [4, 65], ⟨234, true, (115639/1000000)⟩⟩]
def state58 : List Endpoint := [⟨234, true, (115639/1000000)⟩, ⟨469, true, (209371/500000)⟩, ⟨146, true, (87309/250000)⟩, ⟨456, true, (60963/200000)⟩, ⟨145, false, (21431/40000)⟩, ⟨235, true, (177627/500000)⟩, ⟨89, true, (40817/100000)⟩, ⟨18, true, (22207/62500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 105, [8, 54], ⟨156, false, (89037/200000)⟩⟩, ⟨.polynomial 93, [54, 53], ⟨569, false, (87621/200000)⟩⟩, ⟨.polynomial 53, [5, 17], ⟨145, true, (170001/1000000)⟩⟩, ⟨.polynomial 87, [13], ⟨13, true, (427553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [77, 90, 48, 50, 98, 9, 87], ⟨356, true, (436381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [78, 91, 49, 51, 22, 33, 42], ⟨369, true, (252089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [79, 92, 50, 52, 33, 93, 31], ⟨567, true, (117923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [80, 93, 51, 53, 14, 37], ⟨168, true, (69203/500000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (69203/500000)⟩, ⟨567, true, (117923/1000000)⟩, ⟨369, true, (252089/1000000)⟩, ⟨356, true, (436381/1000000)⟩, ⟨13, true, (427553/1000000)⟩, ⟨145, true, (170001/1000000)⟩, ⟨569, false, (87621/200000)⟩, ⟨156, false, (89037/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [81, 94, 52, 54, 14, 34, 82], ⟨689, true, (204613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [25, 48, 36, 50, 106, 9, 14], ⟨237, true, (42897/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [26, 49, 37, 51, 106, 98, 58], ⟨278, true, (32823/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,2, false⟩, [81, 13, 55, 56, 58, 30], ⟨26, true, (110737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [82, 14, 56, 57, 107, 8], ⟨36, true, (15131/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [83, 15, 57, 58, 62, 93, 90], ⟨569, true, (62199/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [84, 93, 72, 55, 35, 87], ⟨27, false, (485857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [85, 94, 73, 56, 84, 106], ⟨79, false, (506841/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, false, (506841/1000000)⟩, ⟨27, false, (485857/1000000)⟩, ⟨569, true, (62199/250000)⟩, ⟨36, true, (15131/100000)⟩, ⟨26, true, (110737/1000000)⟩, ⟨278, true, (32823/200000)⟩, ⟨237, true, (42897/250000)⟩, ⟨689, true, (204613/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [86, 95, 74, 57, 65, 96, 93], ⟨579, true, (16811/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [86, 18, 107, 62, 33, 79], ⟨456, false, (488613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 40, 62, 110, 65, 49, 69], ⟨246, true, (288173/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [33, 55, 76, 63, 69, 60], ⟨46, true, (201241/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [4, 76, 110, 77, 75, 26], ⟨68, true, (119593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [88, 103, 108, 11, 59, 58, 98], ⟨179, true, (1613/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [88, 61, 109, 62, 41, 72, 32], ⟨17, true, (193331/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [89, 62, 110, 63, 11, 3, 115], ⟨67, true, (22009/200000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (22009/200000)⟩, ⟨17, true, (193331/500000)⟩, ⟨179, true, (1613/15625)⟩, ⟨68, true, (119593/1000000)⟩, ⟨46, true, (201241/1000000)⟩, ⟨246, true, (288173/1000000)⟩, ⟨456, false, (488613/1000000)⟩, ⟨579, true, (16811/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨67, true, (22009/200000)⟩, ⟨17, true, (193331/500000)⟩, ⟨179, true, (1613/15625)⟩, ⟨68, true, (119593/1000000)⟩, ⟨46, true, (201241/1000000)⟩, ⟨246, true, (288173/1000000)⟩, ⟨456, false, (488613/1000000)⟩, ⟨579, true, (16811/125000)⟩, ⟨79, false, (506841/1000000)⟩, ⟨27, false, (485857/1000000)⟩, ⟨569, true, (62199/250000)⟩, ⟨36, true, (15131/100000)⟩, ⟨26, true, (110737/1000000)⟩, ⟨278, true, (32823/200000)⟩, ⟨237, true, (42897/250000)⟩, ⟨689, true, (204613/1000000)⟩, ⟨168, true, (69203/500000)⟩, ⟨567, true, (117923/1000000)⟩, ⟨369, true, (252089/1000000)⟩, ⟨356, true, (436381/1000000)⟩, ⟨13, true, (427553/1000000)⟩, ⟨145, true, (170001/1000000)⟩, ⟨569, false, (87621/200000)⟩, ⟨156, false, (89037/200000)⟩, ⟨234, true, (115639/1000000)⟩, ⟨469, true, (209371/500000)⟩, ⟨146, true, (87309/250000)⟩, ⟨456, true, (60963/200000)⟩, ⟨145, false, (21431/40000)⟩, ⟨58, true, (41591/100000)⟩, ⟨15, true, (427553/1000000)⟩, ⟨49, true, (716719/1000000)⟩, ⟨469, false, (546449/1000000)⟩, ⟨146, false, (452451/1000000)⟩, ⟨45, false, (82427/125000)⟩, ⟨39, true, (485197/1000000)⟩, ⟨29, true, (352283/1000000)⟩, ⟨25, false, (686423/1000000)⟩, ⟨25, true, (61769/200000)⟩, ⟨157, true, (145169/1000000)⟩, ⟨57, true, (74117/500000)⟩, ⟨123, true, (275451/1000000)⟩, ⟨269, true, (150691/1000000)⟩, ⟨127, true, (260503/1000000)⟩, ⟨479, true, (120139/1000000)⟩, ⟨167, true, (40809/250000)⟩, ⟨457, true, (23893/250000)⟩, ⟨247, true, (81637/500000)⟩, ⟨48, true, (17449/125000)⟩, ⟨16, true, (100657/1000000)⟩, ⟨24, true, (45641/200000)⟩, ⟨59, true, (214457/500000)⟩, ⟨14, true, (141711/200000)⟩, ⟨124, true, (517713/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 36, 39, 40, 41, 42, 44, 48, 49, 51, 53, 56, 57, 59, 60, 63, 64, 66, 68, 71, 73, 74, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 121] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [59, 46, 80, 47, 36, 31, 51], ⟨79, true, (83907/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [60, 47, 81, 48, 43, 26, 11], ⟨679, true, (105017/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [8, 19, 73, 48, 50, 31, 5], ⟨78, true, (180819/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [36, 48, 74, 75, 55, 7], ⟨47, true, (37401/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [37, 49, 75, 76, 38, 34, 88], ⟨57, false, (35167/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [38, 50, 76, 77, 58, 10], ⟨247, true, (165647/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [39, 51, 77, 78, 27, 33], ⟨457, true, (97597/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, true⟩, [40, 52, 78, 79, 35, 30], ⟨157, false, (101757/250000)⟩⟩]
def state62 : List Endpoint := [⟨157, false, (101757/250000)⟩, ⟨457, true, (97597/1000000)⟩, ⟨247, true, (165647/1000000)⟩, ⟨57, false, (35167/125000)⟩, ⟨47, true, (37401/200000)⟩, ⟨78, true, (180819/1000000)⟩, ⟨679, true, (105017/500000)⟩, ⟨79, true, (83907/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [41, 53, 79, 80, 40, 76], ⟨679, false, (75673/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [41, 7, 53, 80, 59, 21, 45], ⟨27, true, (39399/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [42, 8, 54, 81, 97, 21, 45], ⟨37, true, (64677/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [43, 9, 55, 82, 66, 33], ⟨579, false, (14543/50000)⟩⟩, ⟨.polynomial 57, [12, 83], ⟨14, true, (141979/200000)⟩⟩, ⟨.polynomial 81, [25, 62, 92], ⟨12, true, (152197/500000)⟩⟩, ⟨.polynomial 82, [26, 96, 56], ⟨29, true, (88607/250000)⟩⟩, ⟨.polynomial 59, [26, 97, 33], ⟨39, true, (496399/1000000)⟩⟩]
def state63 : List Endpoint := [⟨39, true, (496399/1000000)⟩, ⟨29, true, (88607/250000)⟩, ⟨12, true, (152197/500000)⟩, ⟨14, true, (141979/200000)⟩, ⟨579, false, (14543/50000)⟩, ⟨37, true, (64677/250000)⟩, ⟨27, true, (39399/200000)⟩, ⟨679, false, (75673/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [12, 56, 9], ⟨45, true, (108209/250000)⟩⟩, ⟨.polynomial 0, [80, 21, 66], ⟨146, false, (451091/1000000)⟩⟩, ⟨.polynomial 61, [81, 19, 90], ⟨47, false, (273327/1000000)⟩⟩, ⟨.polynomial 61, [82, 15, 91], ⟨17, false, (59123/125000)⟩⟩, ⟨.polynomial 94, [16, 19, 64], ⟨49, true, (726679/1000000)⟩⟩, ⟨.polynomial 62, [61, 18, 90], ⟨58, true, (422053/1000000)⟩⟩, ⟨.polynomial 2, [106, 104, 32], ⟨59, true, (108699/250000)⟩⟩, ⟨.polynomial 106, [72, 26, 39], ⟨18, true, (5604/15625)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (5604/15625)⟩, ⟨59, true, (108699/250000)⟩, ⟨58, true, (422053/1000000)⟩, ⟨49, true, (726679/1000000)⟩, ⟨17, false, (59123/125000)⟩, ⟨47, false, (273327/1000000)⟩, ⟨146, false, (451091/1000000)⟩, ⟨45, true, (108209/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [27, 106, 39], ⟨89, true, (208603/500000)⟩⟩, ⟨.polynomial 64, [39, 105, 100], ⟨235, true, (89397/250000)⟩⟩, ⟨.polynomial 107, [20, 106, 19], ⟨245, true, (89061/250000)⟩⟩, ⟨.polynomial 108, [21, 70, 99], ⟨124, true, (10383/20000)⟩⟩, ⟨.polynomial 65, [108, 41, 97], ⟨258, true, (70023/200000)⟩⟩, ⟨.polynomial 66, [22, 100, 46], ⟨456, true, (7713/25000)⟩⟩, ⟨.polynomial 3, [118, 17, 16, 117, 94], ⟨24, true, (28813/125000)⟩⟩, ⟨.polynomial 109, [119, 7, 17, 116, 95], ⟨28, true, (93431/1000000)⟩⟩]
def state65 : List Endpoint := [⟨28, true, (93431/1000000)⟩, ⟨24, true, (28813/125000)⟩, ⟨456, true, (7713/25000)⟩, ⟨258, true, (70023/200000)⟩, ⟨124, true, (10383/20000)⟩, ⟨245, true, (89061/250000)⟩, ⟨235, true, (89397/250000)⟩, ⟨89, true, (208603/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨28, true, (93431/1000000)⟩, ⟨24, true, (28813/125000)⟩, ⟨456, true, (7713/25000)⟩, ⟨258, true, (70023/200000)⟩, ⟨124, true, (10383/20000)⟩, ⟨245, true, (89061/250000)⟩, ⟨235, true, (89397/250000)⟩, ⟨89, true, (208603/500000)⟩, ⟨59, true, (108699/250000)⟩, ⟨58, true, (422053/1000000)⟩, ⟨49, true, (726679/1000000)⟩, ⟨17, false, (59123/125000)⟩, ⟨47, false, (273327/1000000)⟩, ⟨146, false, (451091/1000000)⟩, ⟨45, true, (108209/250000)⟩, ⟨39, true, (496399/1000000)⟩, ⟨29, true, (88607/250000)⟩, ⟨12, true, (152197/500000)⟩, ⟨14, true, (141979/200000)⟩, ⟨579, false, (14543/50000)⟩, ⟨37, true, (64677/250000)⟩, ⟨27, true, (39399/200000)⟩, ⟨679, false, (75673/250000)⟩, ⟨157, false, (101757/250000)⟩, ⟨57, false, (35167/125000)⟩, ⟨47, true, (37401/200000)⟩, ⟨78, true, (180819/1000000)⟩, ⟨679, true, (105017/500000)⟩, ⟨79, true, (83907/200000)⟩, ⟨67, true, (22009/200000)⟩, ⟨17, true, (193331/500000)⟩, ⟨179, true, (1613/15625)⟩, ⟨246, true, (288173/1000000)⟩, ⟨579, true, (16811/125000)⟩, ⟨79, false, (506841/1000000)⟩, ⟨27, false, (485857/1000000)⟩, ⟨689, true, (204613/1000000)⟩, ⟨567, true, (117923/1000000)⟩, ⟨369, true, (252089/1000000)⟩, ⟨356, true, (436381/1000000)⟩, ⟨13, true, (427553/1000000)⟩, ⟨145, true, (170001/1000000)⟩, ⟨156, false, (89037/200000)⟩, ⟨234, true, (115639/1000000)⟩, ⟨146, true, (87309/250000)⟩, ⟨15, true, (427553/1000000)⟩, ⟨45, false, (82427/125000)⟩, ⟨25, false, (686423/1000000)⟩, ⟨25, true, (61769/200000)⟩, ⟨157, true, (145169/1000000)⟩, ⟨123, true, (275451/1000000)⟩, ⟨16, true, (100657/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 41, 47, 49, 50, 51, 52, 53, 55, 56, 58, 62, 66, 69, 70, 71, 73, 81, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [21, 80, 16, 29, 34], ⟨26, true, (113099/1000000)⟩⟩, ⟨.polynomial 110, [21, 81, 16, 30, 35], ⟨36, true, (9703/62500)⟩⟩, ⟨.polynomial 68, [20, 31, 27, 53, 13], ⟨46, true, (102481/500000)⟩⟩, ⟨.polynomial 69, [21, 83, 0, 84, 63], ⟨16, true, (12671/125000)⟩⟩, ⟨.polynomial 95, [33, 11, 84, 30, 38], ⟨68, true, (123761/1000000)⟩⟩, ⟨.polynomial 12, [90, 77, 19, 80, 59], ⟨48, true, (141523/1000000)⟩⟩, ⟨.polynomial 13, [24, 75, 3, 76, 19], ⟨47, true, (188613/1000000)⟩⟩, ⟨.polynomial 111, [50, 79, 12, 82, 61], ⟨248, true, (93307/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (93307/1000000)⟩, ⟨47, true, (188613/1000000)⟩, ⟨48, true, (141523/1000000)⟩, ⟨68, true, (123761/1000000)⟩, ⟨16, true, (12671/125000)⟩, ⟨46, true, (102481/500000)⟩, ⟨36, true, (9703/62500)⟩, ⟨26, true, (113099/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 15, [12, 77, 40, 78, 21], ⟨247, true, (166443/1000000)⟩⟩, ⟨.polynomial 96, [50, 78, 11, 79, 22], ⟨457, true, (19731/200000)⟩⟩, ⟨.polynomial 97, [27, 84, 55, 60, 72], ⟨125, true, (422731/1000000)⟩⟩, ⟨.polynomial 17, [29, 79, 92, 52, 70], ⟨149, true, (123987/1000000)⟩⟩, ⟨.polynomial 18, [62, 56, 89, 88, 68], ⟨136, true, (156631/1000000)⟩⟩, ⟨.polynomial 19, [17, 79, 90, 1, 26], ⟨129, true, (132593/1000000)⟩⟩, ⟨.polynomial 20, [88, 80, 1, 82, 56], ⟨139, true, (143369/1000000)⟩⟩, ⟨.polynomial 71, [45, 84, 44, 85, 27], ⟨167, true, (33801/200000)⟩⟩]
def state67 : List Endpoint := [⟨167, true, (33801/200000)⟩, ⟨139, true, (143369/1000000)⟩, ⟨129, true, (132593/1000000)⟩, ⟨136, true, (156631/1000000)⟩, ⟨149, true, (123987/1000000)⟩, ⟨125, true, (422731/1000000)⟩, ⟨457, true, (19731/200000)⟩, ⟨247, true, (166443/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 90, [9, 47, 44, 86, 27], ⟨479, true, (15457/125000)⟩⟩, ⟨.polynomial 23, [23, 10, 90, 18, 95, 102, 63], ⟨237, true, (174687/1000000)⟩⟩, ⟨.polynomial 24, [7, 11, 67, 19, 96, 36, 64], ⟨127, true, (135889/500000)⟩⟩, ⟨.polynomial 26, [96, 29, 85, 20, 5, 16, 80], ⟨269, true, (154311/1000000)⟩⟩, ⟨.polynomial 27, [61, 100, 64, 28, 22, 101, 80], ⟨156, true, (46787/200000)⟩⟩, ⟨.polynomial 98, [39, 99, 91, 69, 14, 10, 32], ⟨245, true, (184441/500000)⟩⟩, ⟨.polynomial 99, [96, 22, 67, 101, 62, 25, 85], ⟨128, true, (68153/250000)⟩⟩, ⟨.polynomial 112, [109, 2, 73, 105, 40, 62, 85], ⟨256, true, (273041/1000000)⟩⟩]
def state68 : List Endpoint := [⟨256, true, (273041/1000000)⟩, ⟨128, true, (68153/250000)⟩, ⟨245, true, (184441/500000)⟩, ⟨156, true, (46787/200000)⟩, ⟨269, true, (154311/1000000)⟩, ⟨127, true, (135889/500000)⟩, ⟨237, true, (174687/1000000)⟩, ⟨479, true, (15457/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 91, [110, 73, 64, 102, 41, 97, 48], ⟨123, true, (36243/125000)⟩⟩, ⟨.polynomial 73, [111, 58, 40, 103, 41, 98, 49], ⟨239, true, (325711/1000000)⟩⟩, ⟨.polynomial 74, [27, 59, 36, 104, 42, 16, 81], ⟨57, true, (30473/200000)⟩⟩, ⟨.polynomial 75, [27, 60, 34, 105, 43, 94, 51], ⟨289, true, (149869/500000)⟩⟩, ⟨.polynomial 76, [46, 61, 16, 1, 109, 18, 88], ⟨157, true, (147187/1000000)⟩⟩, ⟨.polynomial 100, [32, 25, 38, 106, 29, 8, 76], ⟨168, true, (70363/500000)⟩⟩, ⟨.polynomial 77, [44, 96, 101, 26, 38, 74, 90], ⟨156, true, (48021/200000)⟩⟩, ⟨.polynomial 101, [66, 55, 109], ⟨25, false, (674193/1000000)⟩⟩]
def state69 : List Endpoint := [⟨25, false, (674193/1000000)⟩, ⟨156, true, (48021/200000)⟩, ⟨168, true, (70363/500000)⟩, ⟨157, true, (147187/1000000)⟩, ⟨289, true, (149869/500000)⟩, ⟨57, true, (30473/200000)⟩, ⟨239, true, (325711/1000000)⟩, ⟨123, true, (36243/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨25, false, (674193/1000000)⟩, ⟨156, true, (48021/200000)⟩, ⟨168, true, (70363/500000)⟩, ⟨157, true, (147187/1000000)⟩, ⟨289, true, (149869/500000)⟩, ⟨57, true, (30473/200000)⟩, ⟨239, true, (325711/1000000)⟩, ⟨123, true, (36243/125000)⟩, ⟨256, true, (273041/1000000)⟩, ⟨128, true, (68153/250000)⟩, ⟨245, true, (184441/500000)⟩, ⟨269, true, (154311/1000000)⟩, ⟨127, true, (135889/500000)⟩, ⟨237, true, (174687/1000000)⟩, ⟨479, true, (15457/125000)⟩, ⟨167, true, (33801/200000)⟩, ⟨139, true, (143369/1000000)⟩, ⟨129, true, (132593/1000000)⟩, ⟨457, true, (19731/200000)⟩, ⟨247, true, (166443/1000000)⟩, ⟨248, true, (93307/1000000)⟩, ⟨47, true, (188613/1000000)⟩, ⟨48, true, (141523/1000000)⟩, ⟨68, true, (123761/1000000)⟩, ⟨16, true, (12671/125000)⟩, ⟨46, true, (102481/500000)⟩, ⟨36, true, (9703/62500)⟩, ⟨26, true, (113099/1000000)⟩, ⟨28, true, (93431/1000000)⟩, ⟨24, true, (28813/125000)⟩, ⟨258, true, (70023/200000)⟩, ⟨59, true, (108699/250000)⟩, ⟨14, true, (141979/200000)⟩, ⟨579, false, (14543/50000)⟩, ⟨37, true, (64677/250000)⟩, ⟨27, true, (39399/200000)⟩, ⟨679, false, (75673/250000)⟩, ⟨157, false, (101757/250000)⟩, ⟨78, true, (180819/1000000)⟩, ⟨679, true, (105017/500000)⟩, ⟨79, true, (83907/200000)⟩, ⟨67, true, (22009/200000)⟩, ⟨17, true, (193331/500000)⟩, ⟨689, true, (204613/1000000)⟩, ⟨567, true, (117923/1000000)⟩, ⟨369, true, (252089/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 40, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 68, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 78, [27, 24, 70], ⟨12, true, (307467/1000000)⟩⟩, ⟨.polynomial 38, [28, 74, 12], ⟨29, true, (36041/100000)⟩⟩, ⟨.polynomial 39, [28, 75, 47], ⟨39, true, (500337/1000000)⟩⟩, ⟨.polynomial 84, [57, 34, 50], ⟨45, false, (326767/500000)⟩⟩, ⟨.polynomial 40, [59, 29, 28], ⟨146, false, (446659/1000000)⟩⟩, ⟨.polynomial 41, [60, 26, 68], ⟨17, false, (29461/62500)⟩⟩, ⟨.polynomial 85, [38, 60, 52], ⟨149, false, (75687/200000)⟩⟩, ⟨.polynomial 80, [32, 61, 80], ⟨469, false, (67671/125000)⟩⟩]
def state70 : List Endpoint := [⟨469, false, (67671/125000)⟩, ⟨149, false, (75687/200000)⟩, ⟨17, false, (29461/62500)⟩, ⟨146, false, (446659/1000000)⟩, ⟨45, false, (326767/500000)⟩, ⟨39, true, (500337/1000000)⟩, ⟨29, true, (36041/100000)⟩, ⟨12, true, (307467/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 102, [29, 48, 22], ⟨49, true, (182951/250000)⟩⟩, ⟨.polynomial 42, [84, 33, 10], ⟨15, true, (434473/1000000)⟩⟩, ⟨.polynomial 44, [15, 48, 70], ⟨58, true, (53273/125000)⟩⟩, ⟨.polynomial 45, [35, 5, 52], ⟨167, false, (259963/1000000)⟩⟩, ⟨.polynomial 103, [36, 35, 14], ⟨18, true, (73171/200000)⟩⟩, ⟨.polynomial 46, [36, 86, 56], ⟨89, true, (210687/500000)⟩⟩, ⟨.polynomial 47, [27, 85, 80], ⟨235, true, (360687/1000000)⟩⟩, ⟨.polynomial 113, [34, 27, 78], ⟨124, true, (531221/1000000)⟩⟩]
def state71 : List Endpoint := [⟨124, true, (531221/1000000)⟩, ⟨235, true, (360687/1000000)⟩, ⟨89, true, (210687/500000)⟩, ⟨18, true, (73171/200000)⟩, ⟨167, false, (259963/1000000)⟩, ⟨58, true, (53273/125000)⟩, ⟨15, true, (434473/1000000)⟩, ⟨49, true, (182951/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 86, [63, 9, 77], ⟨145, false, (106887/200000)⟩⟩, ⟨.polynomial 104, [35, 79, 61], ⟨456, true, (154789/500000)⟩⟩, ⟨.polynomial 50, [81, 80, 33], ⟨146, true, (71001/200000)⟩⟩, ⟨.polynomial 51, [81, 33, 58], ⟨469, true, (42669/100000)⟩⟩, ⟨.polynomial 52, [5, 71], ⟨234, true, (3669/31250)⟩⟩, ⟨.polynomial 105, [9, 58], ⟨156, false, (6746/15625)⟩⟩, ⟨.polynomial 93, [58, 55], ⟨569, false, (13217/31250)⟩⟩, ⟨.polynomial 53, [5, 18], ⟨145, true, (174411/1000000)⟩⟩]
def state72 : List Endpoint := [⟨145, true, (174411/1000000)⟩, ⟨569, false, (13217/31250)⟩, ⟨156, false, (6746/15625)⟩, ⟨234, true, (3669/31250)⟩, ⟨469, true, (42669/100000)⟩, ⟨146, true, (71001/200000)⟩, ⟨456, true, (154789/500000)⟩, ⟨145, false, (106887/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [14], ⟨13, true, (434473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [82, 95, 49, 52, 102, 10, 92], ⟨356, true, (110261/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [83, 96, 50, 53, 23, 32, 42], ⟨369, true, (131307/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [84, 97, 51, 54, 32, 98, 30], ⟨567, true, (59939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [85, 98, 52, 55, 15, 37], ⟨168, true, (28453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [86, 99, 53, 56, 15, 33, 87], ⟨689, true, (42363/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [26, 48, 35, 51, 109, 9, 15], ⟨237, true, (87973/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [27, 49, 36, 52, 59, 51, 61], ⟨278, true, (167441/1000000)⟩⟩]
def state73 : List Endpoint := [⟨278, true, (167441/1000000)⟩, ⟨237, true, (87973/500000)⟩, ⟨689, true, (42363/200000)⟩, ⟨168, true, (28453/200000)⟩, ⟨567, true, (59939/500000)⟩, ⟨369, true, (131307/500000)⟩, ⟨356, true, (110261/250000)⟩, ⟨13, true, (434473/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [87, 13, 56, 57, 63, 96, 93], ⟨569, true, (254143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [88, 96, 75, 54, 87, 107], ⟨79, false, (502131/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [89, 97, 76, 55, 65, 98, 95], ⟨579, true, (67607/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, true⟩, [89, 15, 108, 60, 31, 82], ⟨456, false, (96467/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [89, 37, 60, 111, 65, 46, 20], ⟨246, true, (294131/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [31, 52, 78, 61, 69, 58], ⟨46, true, (206289/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [4, 77, 111, 79, 73, 36], ⟨26, true, (115471/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [5, 78, 112, 80, 73, 36], ⟨36, true, (157567/1000000)⟩⟩]
def state74 : List Endpoint := [⟨36, true, (157567/1000000)⟩, ⟨26, true, (115471/1000000)⟩, ⟨46, true, (206289/1000000)⟩, ⟨246, true, (294131/1000000)⟩, ⟨456, false, (96467/200000)⟩, ⟨579, true, (67607/500000)⟩, ⟨79, false, (502131/1000000)⟩, ⟨569, true, (254143/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [6, 79, 113, 81, 78, 26], ⟨68, true, (31459/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [93, 107, 112, 10, 58, 57, 102], ⟨179, true, (104111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [93, 60, 113, 61, 41, 74, 32], ⟨17, true, (392343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [94, 61, 114, 62, 4, 5, 118], ⟨67, true, (55741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [95, 62, 115, 63, 42, 35, 75], ⟨79, true, (42841/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [96, 63, 116, 64, 56, 25, 12], ⟨679, true, (3361/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,8, false⟩, [10, 18, 108, 64, 68, 35, 5], ⟨78, true, (37529/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [42, 62, 109, 110, 79, 9], ⟨47, true, (4769/25000)⟩⟩]
def state75 : List Endpoint := [⟨47, true, (4769/25000)⟩, ⟨78, true, (37529/200000)⟩, ⟨679, true, (3361/15625)⟩, ⟨79, true, (42841/100000)⟩, ⟨67, true, (55741/500000)⟩, ⟨17, true, (392343/1000000)⟩, ⟨179, true, (104111/1000000)⟩, ⟨68, true, (31459/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨47, true, (4769/25000)⟩, ⟨78, true, (37529/200000)⟩, ⟨679, true, (3361/15625)⟩, ⟨79, true, (42841/100000)⟩, ⟨67, true, (55741/500000)⟩, ⟨17, true, (392343/1000000)⟩, ⟨179, true, (104111/1000000)⟩, ⟨68, true, (31459/250000)⟩, ⟨36, true, (157567/1000000)⟩, ⟨26, true, (115471/1000000)⟩, ⟨46, true, (206289/1000000)⟩, ⟨246, true, (294131/1000000)⟩, ⟨579, true, (67607/500000)⟩, ⟨79, false, (502131/1000000)⟩, ⟨569, true, (254143/1000000)⟩, ⟨278, true, (167441/1000000)⟩, ⟨237, true, (87973/500000)⟩, ⟨689, true, (42363/200000)⟩, ⟨168, true, (28453/200000)⟩, ⟨567, true, (59939/500000)⟩, ⟨369, true, (131307/500000)⟩, ⟨356, true, (110261/250000)⟩, ⟨13, true, (434473/1000000)⟩, ⟨145, true, (174411/1000000)⟩, ⟨569, false, (13217/31250)⟩, ⟨156, false, (6746/15625)⟩, ⟨234, true, (3669/31250)⟩, ⟨146, true, (71001/200000)⟩, ⟨456, true, (154789/500000)⟩, ⟨145, false, (106887/200000)⟩, ⟨124, true, (531221/1000000)⟩, ⟨15, true, (434473/1000000)⟩, ⟨469, false, (67671/125000)⟩, ⟨146, false, (446659/1000000)⟩, ⟨45, false, (326767/500000)⟩, ⟨39, true, (500337/1000000)⟩, ⟨29, true, (36041/100000)⟩, ⟨25, false, (674193/1000000)⟩, ⟨157, true, (147187/1000000)⟩, ⟨57, true, (30473/200000)⟩, ⟨123, true, (36243/125000)⟩, ⟨256, true, (273041/1000000)⟩, ⟨245, true, (184441/500000)⟩, ⟨269, true, (154311/1000000)⟩, ⟨127, true, (135889/500000)⟩, ⟨479, true, (15457/125000)⟩, ⟨167, true, (33801/200000)⟩, ⟨16, true, (12671/125000)⟩, ⟨24, true, (28813/125000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 38, 40, 43, 44, 45, 46, 48, 51, 53, 55, 56, 58, 59, 60, 62, 63, 72, 77, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [33, 46, 63, 64, 34, 31, 76], ⟨57, false, (6789/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [34, 47, 64, 65, 31, 12], ⟨247, true, (21481/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [35, 48, 65, 66, 25, 30], ⟨457, true, (25193/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, true⟩, [36, 49, 66, 67, 32, 28], ⟨157, false, (200889/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [37, 50, 67, 68, 36, 64], ⟨679, false, (148283/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [37, 7, 50, 68, 53, 14, 41], ⟨27, true, (101627/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [38, 8, 51, 69, 85, 14, 41], ⟨37, true, (53249/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [39, 9, 52, 70, 56, 31], ⟨579, false, (140587/500000)⟩⟩]
def state76 : List Endpoint := [⟨579, false, (140587/500000)⟩, ⟨37, true, (53249/200000)⟩, ⟨27, true, (101627/500000)⟩, ⟨679, false, (148283/500000)⟩, ⟨157, false, (200889/500000)⟩, ⟨457, true, (25193/250000)⟩, ⟨247, true, (21481/125000)⟩, ⟨57, false, (6789/25000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 57, [12, 71], ⟨14, true, (177833/250000)⟩⟩, ⟨.polynomial 81, [18, 56, 80], ⟨12, true, (309839/1000000)⟩⟩, ⟨.polynomial 82, [19, 84, 53], ⟨29, true, (181391/500000)⟩⟩, ⟨.polynomial 59, [19, 85, 31], ⟨39, true, (513181/1000000)⟩⟩, ⟨.polynomial 60, [12, 51, 9], ⟨45, true, (443897/1000000)⟩⟩, ⟨.polynomial 0, [70, 23, 60], ⟨146, false, (111333/250000)⟩⟩, ⟨.polynomial 61, [71, 19, 78], ⟨47, false, (133823/500000)⟩⟩, ⟨.polynomial 61, [72, 15, 79], ⟨17, false, (469229/1000000)⟩⟩]
def state77 : List Endpoint := [⟨17, false, (469229/1000000)⟩, ⟨47, false, (133823/500000)⟩, ⟨146, false, (111333/250000)⟩, ⟨45, true, (443897/1000000)⟩, ⟨39, true, (513181/1000000)⟩, ⟨29, true, (181391/500000)⟩, ⟨12, true, (309839/1000000)⟩, ⟨14, true, (177833/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 94, [16, 19, 61], ⟨49, true, (371413/500000)⟩⟩, ⟨.polynomial 62, [56, 18, 78], ⟨58, true, (43301/100000)⟩⟩, ⟨.polynomial 2, [94, 92, 32], ⟨59, true, (440143/1000000)⟩⟩, ⟨.polynomial 114, [3, 66, 23], ⟨167, false, (256379/1000000)⟩⟩, ⟨.polynomial 106, [67, 27, 38], ⟨18, true, (369469/1000000)⟩⟩, ⟨.polynomial 63, [28, 95, 38], ⟨89, true, (430651/1000000)⟩⟩, ⟨.polynomial 64, [38, 94, 89], ⟨235, true, (180973/500000)⟩⟩, ⟨.polynomial 108, [21, 67, 87], ⟨124, true, (268313/500000)⟩⟩]
def state78 : List Endpoint := [⟨124, true, (268313/500000)⟩, ⟨235, true, (180973/500000)⟩, ⟨89, true, (430651/1000000)⟩, ⟨18, true, (369469/1000000)⟩, ⟨167, false, (256379/1000000)⟩, ⟨59, true, (440143/1000000)⟩, ⟨58, true, (43301/100000)⟩, ⟨49, true, (371413/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 65, [96, 39, 85], ⟨258, true, (353441/1000000)⟩⟩, ⟨.polynomial 66, [22, 88, 44], ⟨456, true, (6273/20000)⟩⟩, ⟨.polynomial 3, [106, 17, 16, 105, 84], ⟨24, true, (2913/12500)⟩⟩, ⟨.polynomial 109, [107, 6, 17, 104, 85], ⟨28, true, (47861/500000)⟩⟩, ⟨.polynomial 88, [22, 102, 17, 32, 41], ⟨26, true, (29547/250000)⟩⟩, ⟨.polynomial 110, [22, 103, 17, 33, 42], ⟨36, true, (81623/500000)⟩⟩, ⟨.polynomial 68, [21, 34, 30, 77, 14], ⟨46, true, (52553/250000)⟩⟩, ⟨.polynomial 69, [22, 105, 0, 106, 87], ⟨16, true, (102109/1000000)⟩⟩]
def state79 : List Endpoint := [⟨16, true, (102109/1000000)⟩, ⟨46, true, (52553/250000)⟩, ⟨36, true, (81623/500000)⟩, ⟨26, true, (29547/250000)⟩, ⟨28, true, (47861/500000)⟩, ⟨24, true, (2913/12500)⟩, ⟨456, true, (6273/20000)⟩, ⟨258, true, (353441/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 95, [36, 10, 106, 33, 45], ⟨68, true, (65183/500000)⟩⟩, ⟨.polynomial 13, [24, 96, 2, 97, 19], ⟨47, true, (3007/15625)⟩⟩, ⟨.polynomial 111, [60, 100, 76, 103, 84], ⟨248, true, (24039/250000)⟩⟩, ⟨.polynomial 15, [11, 98, 46, 99, 21], ⟨247, true, (173489/1000000)⟩⟩, ⟨.polynomial 96, [59, 99, 10, 100, 22], ⟨457, true, (101923/1000000)⟩⟩, ⟨.polynomial 97, [27, 105, 68, 77, 95], ⟨125, true, (43953/100000)⟩⟩, ⟨.polynomial 17, [29, 100, 113, 61, 93], ⟨149, true, (124811/1000000)⟩⟩, ⟨.polynomial 18, [79, 66, 110, 109, 91], ⟨136, true, (82157/500000)⟩⟩]
def state80 : List Endpoint := [⟨136, true, (82157/500000)⟩, ⟨149, true, (124811/1000000)⟩, ⟨125, true, (43953/100000)⟩, ⟨457, true, (101923/1000000)⟩, ⟨247, true, (173489/1000000)⟩, ⟨248, true, (24039/250000)⟩, ⟨47, true, (3007/15625)⟩, ⟨68, true, (65183/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨136, true, (82157/500000)⟩, ⟨149, true, (124811/1000000)⟩, ⟨125, true, (43953/100000)⟩, ⟨457, true, (101923/1000000)⟩, ⟨247, true, (173489/1000000)⟩, ⟨248, true, (24039/250000)⟩, ⟨47, true, (3007/15625)⟩, ⟨68, true, (65183/500000)⟩, ⟨16, true, (102109/1000000)⟩, ⟨46, true, (52553/250000)⟩, ⟨36, true, (81623/500000)⟩, ⟨26, true, (29547/250000)⟩, ⟨28, true, (47861/500000)⟩, ⟨24, true, (2913/12500)⟩, ⟨456, true, (6273/20000)⟩, ⟨258, true, (353441/1000000)⟩, ⟨124, true, (268313/500000)⟩, ⟨235, true, (180973/500000)⟩, ⟨18, true, (369469/1000000)⟩, ⟨167, false, (256379/1000000)⟩, ⟨59, true, (440143/1000000)⟩, ⟨58, true, (43301/100000)⟩, ⟨49, true, (371413/500000)⟩, ⟨17, false, (469229/1000000)⟩, ⟨47, false, (133823/500000)⟩, ⟨146, false, (111333/250000)⟩, ⟨45, true, (443897/1000000)⟩, ⟨39, true, (513181/1000000)⟩, ⟨29, true, (181391/500000)⟩, ⟨12, true, (309839/1000000)⟩, ⟨14, true, (177833/250000)⟩, ⟨579, false, (140587/500000)⟩, ⟨37, true, (53249/200000)⟩, ⟨27, true, (101627/500000)⟩, ⟨679, false, (148283/500000)⟩, ⟨157, false, (200889/500000)⟩, ⟨57, false, (6789/25000)⟩, ⟨78, true, (37529/200000)⟩, ⟨679, true, (3361/15625)⟩, ⟨79, true, (42841/100000)⟩, ⟨67, true, (55741/500000)⟩, ⟨17, true, (392343/1000000)⟩, ⟨179, true, (104111/1000000)⟩, ⟨579, true, (67607/500000)⟩, ⟨79, false, (502131/1000000)⟩, ⟨689, true, (42363/200000)⟩, ⟨567, true, (59939/500000)⟩, ⟨369, true, (131307/500000)⟩, ⟨356, true, (110261/250000)⟩, ⟨13, true, (434473/1000000)⟩, ⟨145, true, (174411/1000000)⟩, ⟨156, false, (6746/15625)⟩, ⟨146, true, (71001/200000)⟩, ⟨45, false, (326767/500000)⟩, ⟨25, false, (674193/1000000)⟩, ⟨157, true, (147187/1000000)⟩, ⟨123, true, (36243/125000)⟩, ⟨256, true, (273041/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 44, 45, 46, 52, 53, 57, 59, 60, 61, 62, 63, 65, 67, 74, 77, 78, 80, 81, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 19, [16, 68, 79, 1, 25], ⟨129, true, (138129/1000000)⟩⟩, ⟨.polynomial 20, [77, 69, 1, 71, 52], ⟨139, true, (9343/62500)⟩⟩, ⟨.polynomial 71, [43, 73, 42, 74, 26], ⟨167, true, (87533/500000)⟩⟩, ⟨.polynomial 90, [9, 45, 42, 75, 26], ⟨479, true, (127609/1000000)⟩⟩, ⟨.polynomial 23, [21, 10, 79, 17, 84, 91, 57], ⟨237, true, (180001/1000000)⟩⟩, ⟨.polynomial 24, [7, 11, 60, 18, 85, 35, 58], ⟨127, true, (283139/1000000)⟩⟩, ⟨.polynomial 26, [85, 28, 74, 19, 5, 15, 71], ⟨269, true, (9943/62500)⟩⟩, ⟨.polynomial 27, [57, 89, 59, 27, 21, 90, 71], ⟨156, true, (120121/500000)⟩⟩]
def state81 : List Endpoint := [⟨156, true, (120121/500000)⟩, ⟨269, true, (9943/62500)⟩, ⟨127, true, (283139/1000000)⟩, ⟨237, true, (180001/1000000)⟩, ⟨479, true, (127609/1000000)⟩, ⟨167, true, (87533/500000)⟩, ⟨139, true, (9343/62500)⟩, ⟨129, true, (138129/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 115, [58, 47, 80, 28, 11, 91, 72], ⟨157, true, (29817/200000)⟩⟩, ⟨.polynomial 29, [61, 89, 80, 11, 81, 66, 28], ⟨245, true, (387257/1000000)⟩⟩, ⟨.polynomial 116, [83, 43, 30, 14, 32, 90, 63], ⟨279, true, (251471/1000000)⟩⟩, ⟨.polynomial 112, [99, 3, 67, 95, 40, 59, 77], ⟨256, true, (281761/1000000)⟩⟩, ⟨.polynomial 91, [100, 3, 61, 92, 41, 87, 48], ⟨123, true, (305957/1000000)⟩⟩, ⟨.polynomial 73, [101, 56, 40, 93, 41, 88, 49], ⟨239, true, (346293/1000000)⟩⟩, ⟨.polynomial 74, [27, 57, 36, 94, 42, 17, 74], ⟨57, true, (156953/1000000)⟩⟩, ⟨.polynomial 117, [44, 84, 33, 95, 27, 6, 51], ⟨128, true, (28519/100000)⟩⟩]
def state82 : List Endpoint := [⟨128, true, (28519/100000)⟩, ⟨57, true, (156953/1000000)⟩, ⟨239, true, (346293/1000000)⟩, ⟨123, true, (305957/1000000)⟩, ⟨256, true, (281761/1000000)⟩, ⟨279, true, (251471/1000000)⟩, ⟨245, true, (387257/1000000)⟩, ⟨157, true, (29817/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 76, [46, 59, 17, 1, 99, 19, 80], ⟨157, true, (74613/500000)⟩⟩, ⟨.polynomial 100, [32, 25, 38, 96, 29, 9, 71], ⟨168, true, (14737/100000)⟩⟩, ⟨.polynomial 77, [44, 86, 91, 26, 38, 70, 82], ⟨156, true, (123331/500000)⟩⟩, ⟨.polynomial 78, [30, 27, 98], ⟨12, true, (313297/1000000)⟩⟩, ⟨.polynomial 38, [31, 102, 13], ⟨29, true, (92569/250000)⟩⟩, ⟨.polynomial 39, [31, 103, 68], ⟨39, true, (25943/50000)⟩⟩, ⟨.polynomial 84, [86, 42, 80], ⟨45, false, (648187/1000000)⟩⟩, ⟨.polynomial 40, [88, 32, 31], ⟨146, false, (110167/250000)⟩⟩]
def state83 : List Endpoint := [⟨146, false, (110167/250000)⟩, ⟨45, false, (648187/1000000)⟩, ⟨39, true, (25943/50000)⟩, ⟨29, true, (92569/250000)⟩, ⟨12, true, (313297/1000000)⟩, ⟨156, true, (123331/500000)⟩, ⟨168, true, (14737/100000)⟩, ⟨157, true, (74613/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨146, false, (110167/250000)⟩, ⟨45, false, (648187/1000000)⟩, ⟨39, true, (25943/50000)⟩, ⟨29, true, (92569/250000)⟩, ⟨12, true, (313297/1000000)⟩, ⟨156, true, (123331/500000)⟩, ⟨168, true, (14737/100000)⟩, ⟨157, true, (74613/500000)⟩, ⟨128, true, (28519/100000)⟩, ⟨57, true, (156953/1000000)⟩, ⟨239, true, (346293/1000000)⟩, ⟨123, true, (305957/1000000)⟩, ⟨256, true, (281761/1000000)⟩, ⟨279, true, (251471/1000000)⟩, ⟨245, true, (387257/1000000)⟩, ⟨269, true, (9943/62500)⟩, ⟨127, true, (283139/1000000)⟩, ⟨237, true, (180001/1000000)⟩, ⟨479, true, (127609/1000000)⟩, ⟨167, true, (87533/500000)⟩, ⟨139, true, (9343/62500)⟩, ⟨129, true, (138129/1000000)⟩, ⟨457, true, (101923/1000000)⟩, ⟨247, true, (173489/1000000)⟩, ⟨248, true, (24039/250000)⟩, ⟨47, true, (3007/15625)⟩, ⟨68, true, (65183/500000)⟩, ⟨16, true, (102109/1000000)⟩, ⟨46, true, (52553/250000)⟩, ⟨26, true, (29547/250000)⟩, ⟨28, true, (47861/500000)⟩, ⟨24, true, (2913/12500)⟩, ⟨258, true, (353441/1000000)⟩, ⟨59, true, (440143/1000000)⟩, ⟨14, true, (177833/250000)⟩, ⟨579, false, (140587/500000)⟩, ⟨37, true, (53249/200000)⟩, ⟨679, false, (148283/500000)⟩, ⟨157, false, (200889/500000)⟩, ⟨78, true, (37529/200000)⟩, ⟨679, true, (3361/15625)⟩, ⟨79, true, (42841/100000)⟩, ⟨67, true, (55741/500000)⟩, ⟨17, true, (392343/1000000)⟩, ⟨79, false, (502131/1000000)⟩, ⟨689, true, (42363/200000)⟩, ⟨567, true, (59939/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 44, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65, 68, 69, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 41, [54, 25, 61], ⟨17, false, (467541/1000000)⟩⟩, ⟨.polynomial 102, [26, 42, 19], ⟨49, true, (748467/1000000)⟩⟩, ⟨.polynomial 102, [27, 55, 43], ⟨479, false, (27309/125000)⟩⟩, ⟨.polynomial 42, [76, 30, 8], ⟨15, true, (441771/1000000)⟩⟩, ⟨.polynomial 118, [13, 48, 39], ⟨59, false, (39147/62500)⟩⟩, ⟨.polynomial 45, [32, 4, 47], ⟨167, false, (5079/20000)⟩⟩, ⟨.polynomial 103, [33, 32, 12], ⟨18, true, (75969/200000)⟩⟩, ⟨.polynomial 46, [33, 78, 52], ⟨89, true, (435181/1000000)⟩⟩]
def state84 : List Endpoint := [⟨89, true, (435181/1000000)⟩, ⟨18, true, (75969/200000)⟩, ⟨167, false, (5079/20000)⟩, ⟨59, false, (39147/62500)⟩, ⟨15, true, (441771/1000000)⟩, ⟨479, false, (27309/125000)⟩, ⟨49, true, (748467/1000000)⟩, ⟨17, false, (467541/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 47, [25, 77, 72], ⟨235, true, (366001/1000000)⟩⟩, ⟨.polynomial 113, [32, 25, 70], ⟨124, true, (137407/250000)⟩⟩, ⟨.polynomial 119, [33, 23, 28], ⟨249, true, (552569/1000000)⟩⟩, ⟨.polynomial 104, [33, 71, 57], ⟨456, true, (314801/1000000)⟩⟩, ⟨.polynomial 50, [73, 72, 31], ⟨146, true, (180533/500000)⟩⟩, ⟨.polynomial 51, [73, 31, 53], ⟨469, true, (435713/1000000)⟩⟩, ⟨.polynomial 52, [5, 65], ⟨234, true, (59569/500000)⟩⟩, ⟨.polynomial 105, [9, 53], ⟨156, false, (209097/500000)⟩⟩]
def state85 : List Endpoint := [⟨156, false, (209097/500000)⟩, ⟨234, true, (59569/500000)⟩, ⟨469, true, (435713/1000000)⟩, ⟨146, true, (180533/500000)⟩, ⟨456, true, (314801/1000000)⟩, ⟨249, true, (552569/1000000)⟩, ⟨124, true, (137407/250000)⟩, ⟨235, true, (366001/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 93, [53, 51], ⟨569, false, (204487/500000)⟩⟩, ⟨.polynomial 53, [5, 17], ⟨145, true, (179197/1000000)⟩⟩, ⟨.polynomial 87, [14], ⟨13, true, (441771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [75, 87, 46, 48, 94, 10, 84], ⟨356, true, (445753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [76, 88, 47, 49, 22, 30, 40], ⟨369, true, (137557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [77, 89, 48, 50, 30, 90, 28], ⟨567, true, (24411/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [78, 90, 49, 51, 15, 30], ⟨168, true, (18587/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [24, 45, 32, 48, 100, 8, 14], ⟨237, true, (180383/1000000)⟩⟩]
def state86 : List Endpoint := [⟨237, true, (180383/1000000)⟩, ⟨168, true, (18587/125000)⟩, ⟨567, true, (24411/200000)⟩, ⟨369, true, (137557/500000)⟩, ⟨356, true, (445753/1000000)⟩, ⟨13, true, (441771/1000000)⟩, ⟨145, true, (179197/1000000)⟩, ⟨569, false, (204487/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [25, 46, 33, 49, 54, 48, 56], ⟨278, true, (21543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, true⟩, [79, 12, 52, 53, 80, 92], ⟨136, false, (326329/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [80, 13, 53, 54, 59, 88, 85], ⟨569, true, (129729/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [81, 88, 70, 52, 80, 99], ⟨79, false, (248691/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [82, 89, 71, 53, 61, 90, 87], ⟨579, true, (67937/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [82, 47, 70, 54, 60, 32], ⟨27, true, (203847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [25, 3, 101, 103, 61, 44, 19], ⟨246, true, (303381/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [30, 50, 73, 58, 65, 56], ⟨46, true, (105821/500000)⟩⟩]
def state87 : List Endpoint := [⟨46, true, (105821/500000)⟩, ⟨246, true, (303381/1000000)⟩, ⟨27, true, (203847/1000000)⟩, ⟨579, true, (67937/500000)⟩, ⟨79, false, (248691/500000)⟩, ⟨569, true, (129729/500000)⟩, ⟨136, false, (326329/1000000)⟩, ⟨278, true, (21543/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [4, 72, 103, 74, 2, 35], ⟨26, true, (121107/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [5, 73, 104, 75, 69, 35], ⟨36, true, (83039/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [6, 74, 105, 76, 73, 26], ⟨68, true, (66313/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,9, true⟩, [7, 75, 106, 77, 88, 32], ⟨469, false, (535117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [88, 100, 105, 12, 57, 56, 95], ⟨179, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [88, 59, 106, 60, 41, 71, 33], ⟨17, true, (399247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [89, 60, 107, 61, 5, 6, 111], ⟨67, true, (56571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [90, 61, 108, 62, 42, 37, 72], ⟨79, true, (13713/31250)⟩⟩]
def state88 : List Endpoint := [⟨79, true, (13713/31250)⟩, ⟨67, true, (56571/500000)⟩, ⟨17, true, (399247/1000000)⟩, ⟨179, true, (2111/20000)⟩, ⟨469, false, (535117/1000000)⟩, ⟨68, true, (66313/500000)⟩, ⟨36, true, (83039/500000)⟩, ⟨26, true, (121107/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨79, true, (13713/31250)⟩, ⟨67, true, (56571/500000)⟩, ⟨17, true, (399247/1000000)⟩, ⟨179, true, (2111/20000)⟩, ⟨469, false, (535117/1000000)⟩, ⟨68, true, (66313/500000)⟩, ⟨36, true, (83039/500000)⟩, ⟨26, true, (121107/1000000)⟩, ⟨46, true, (105821/500000)⟩, ⟨246, true, (303381/1000000)⟩, ⟨579, true, (67937/500000)⟩, ⟨79, false, (248691/500000)⟩, ⟨569, true, (129729/500000)⟩, ⟨136, false, (326329/1000000)⟩, ⟨278, true, (21543/125000)⟩, ⟨237, true, (180383/1000000)⟩, ⟨168, true, (18587/125000)⟩, ⟨567, true, (24411/200000)⟩, ⟨369, true, (137557/500000)⟩, ⟨356, true, (445753/1000000)⟩, ⟨13, true, (441771/1000000)⟩, ⟨145, true, (179197/1000000)⟩, ⟨569, false, (204487/500000)⟩, ⟨156, false, (209097/500000)⟩, ⟨234, true, (59569/500000)⟩, ⟨469, true, (435713/1000000)⟩, ⟨146, true, (180533/500000)⟩, ⟨456, true, (314801/1000000)⟩, ⟨124, true, (137407/250000)⟩, ⟨15, true, (441771/1000000)⟩, ⟨146, false, (110167/250000)⟩, ⟨45, false, (648187/1000000)⟩, ⟨39, true, (25943/50000)⟩, ⟨29, true, (92569/250000)⟩, ⟨128, true, (28519/100000)⟩, ⟨57, true, (156953/1000000)⟩, ⟨123, true, (305957/1000000)⟩, ⟨256, true, (281761/1000000)⟩, ⟨245, true, (387257/1000000)⟩, ⟨269, true, (9943/62500)⟩, ⟨127, true, (283139/1000000)⟩, ⟨479, true, (127609/1000000)⟩, ⟨167, true, (87533/500000)⟩, ⟨457, true, (101923/1000000)⟩, ⟨247, true, (173489/1000000)⟩, ⟨16, true, (102109/1000000)⟩, ⟨24, true, (2913/12500)⟩, ⟨14, true, (177833/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 36, 40, 41, 42, 43, 48, 49, 51, 52, 54, 55, 56, 58, 59, 62, 63, 67, 71, 74, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [52, 43, 70, 44, 39, 25, 12], ⟨679, true, (27701/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [31, 43, 62, 63, 48, 9], ⟨47, true, (194787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [32, 44, 63, 64, 33, 31, 76], ⟨57, false, (261737/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [33, 45, 64, 65, 31, 12], ⟨247, true, (180021/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [34, 46, 65, 66, 25, 31], ⟨457, true, (52127/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [9, 4, 46, 66, 51, 12, 38], ⟨27, true, (42153/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [10, 5, 47, 67, 82, 12, 38], ⟨37, true, (68941/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,9, true⟩, [11, 6, 48, 68, 55, 29], ⟨579, false, (271647/1000000)⟩⟩]
def state89 : List Endpoint := [⟨579, false, (271647/1000000)⟩, ⟨37, true, (68941/250000)⟩, ⟨27, true, (42153/200000)⟩, ⟨457, true, (52127/500000)⟩, ⟨247, true, (180021/1000000)⟩, ⟨57, false, (261737/1000000)⟩, ⟨47, true, (194787/1000000)⟩, ⟨679, true, (27701/125000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 57, [9, 69], ⟨14, true, (22281/31250)⟩⟩, ⟨.polynomial 81, [16, 54, 78], ⟨12, true, (39527/125000)⟩⟩, ⟨.polynomial 82, [17, 82, 49], ⟨29, true, (74639/200000)⟩⟩, ⟨.polynomial 59, [17, 83, 29], ⟨39, true, (33387/62500)⟩⟩, ⟨.polynomial 60, [10, 47, 7], ⟨45, true, (227997/500000)⟩⟩, ⟨.polynomial 0, [68, 21, 58], ⟨146, false, (219619/500000)⟩⟩, ⟨.polynomial 61, [69, 16, 76], ⟨47, false, (130371/500000)⟩⟩, ⟨.polynomial 61, [70, 13, 77], ⟨17, false, (232601/500000)⟩⟩]
def state90 : List Endpoint := [⟨17, false, (232601/500000)⟩, ⟨47, false, (130371/500000)⟩, ⟨146, false, (219619/500000)⟩, ⟨45, true, (227997/500000)⟩, ⟨39, true, (33387/62500)⟩, ⟨29, true, (74639/200000)⟩, ⟨12, true, (39527/125000)⟩, ⟨14, true, (22281/31250)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 94, [14, 16, 57], ⟨49, true, (190303/250000)⟩⟩, ⟨.polynomial 2, [91, 89, 29], ⟨59, true, (222729/500000)⟩⟩, ⟨.polynomial 114, [2, 63, 19], ⟨167, false, (249951/1000000)⟩⟩, ⟨.polynomial 106, [64, 24, 35], ⟨18, true, (383431/1000000)⟩⟩, ⟨.polynomial 64, [35, 90, 85], ⟨235, true, (366383/1000000)⟩⟩, ⟨.polynomial 108, [17, 61, 83], ⟨124, true, (1738/3125)⟩⟩, ⟨.polynomial 65, [92, 36, 81], ⟨258, true, (44793/125000)⟩⟩, ⟨.polynomial 66, [18, 84, 40], ⟨456, true, (319309/1000000)⟩⟩]
def state91 : List Endpoint := [⟨456, true, (319309/1000000)⟩, ⟨258, true, (44793/125000)⟩, ⟨124, true, (1738/3125)⟩, ⟨235, true, (366383/1000000)⟩, ⟨18, true, (383431/1000000)⟩, ⟨167, false, (249951/1000000)⟩, ⟨59, true, (222729/500000)⟩, ⟨49, true, (190303/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 3, [101, 15, 14, 100, 80], ⟨24, true, (236007/1000000)⟩⟩, ⟨.polynomial 88, [19, 97, 14, 26, 36], ⟨26, true, (124301/1000000)⟩⟩, ⟨.polynomial 110, [19, 98, 14, 27, 37], ⟨36, true, (173077/1000000)⟩⟩, ⟨.polynomial 68, [18, 28, 25, 72, 11], ⟨46, true, (216161/1000000)⟩⟩, ⟨.polynomial 69, [19, 100, 0, 101, 82], ⟨16, true, (12869/125000)⟩⟩, ⟨.polynomial 13, [20, 90, 1, 91, 15], ⟨47, true, (196729/1000000)⟩⟩, ⟨.polynomial 111, [54, 94, 68, 97, 79], ⟨248, true, (100131/1000000)⟩⟩, ⟨.polynomial 15, [9, 92, 40, 93, 17], ⟨247, true, (18199/100000)⟩⟩]
def state92 : List Endpoint := [⟨247, true, (18199/100000)⟩, ⟨248, true, (100131/1000000)⟩, ⟨47, true, (196729/1000000)⟩, ⟨16, true, (12869/125000)⟩, ⟨46, true, (216161/1000000)⟩, ⟨36, true, (173077/1000000)⟩, ⟨26, true, (124301/1000000)⟩, ⟨24, true, (236007/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨247, true, (18199/100000)⟩, ⟨248, true, (100131/1000000)⟩, ⟨47, true, (196729/1000000)⟩, ⟨16, true, (12869/125000)⟩, ⟨46, true, (216161/1000000)⟩, ⟨36, true, (173077/1000000)⟩, ⟨26, true, (124301/1000000)⟩, ⟨24, true, (236007/1000000)⟩, ⟨456, true, (319309/1000000)⟩, ⟨258, true, (44793/125000)⟩, ⟨235, true, (366383/1000000)⟩, ⟨18, true, (383431/1000000)⟩, ⟨167, false, (249951/1000000)⟩, ⟨59, true, (222729/500000)⟩, ⟨49, true, (190303/250000)⟩, ⟨17, false, (232601/500000)⟩, ⟨47, false, (130371/500000)⟩, ⟨146, false, (219619/500000)⟩, ⟨45, true, (227997/500000)⟩, ⟨39, true, (33387/62500)⟩, ⟨29, true, (74639/200000)⟩, ⟨12, true, (39527/125000)⟩, ⟨14, true, (22281/31250)⟩, ⟨579, false, (271647/1000000)⟩, ⟨37, true, (68941/250000)⟩, ⟨27, true, (42153/200000)⟩, ⟨57, false, (261737/1000000)⟩, ⟨679, true, (27701/125000)⟩, ⟨79, true, (13713/31250)⟩, ⟨67, true, (56571/500000)⟩, ⟨17, true, (399247/1000000)⟩, ⟨179, true, (2111/20000)⟩, ⟨579, true, (67937/500000)⟩, ⟨79, false, (248691/500000)⟩, ⟨136, false, (326329/1000000)⟩, ⟨567, true, (24411/200000)⟩, ⟨369, true, (137557/500000)⟩, ⟨356, true, (445753/1000000)⟩, ⟨13, true, (441771/1000000)⟩, ⟨145, true, (179197/1000000)⟩, ⟨156, false, (209097/500000)⟩, ⟨146, true, (180533/500000)⟩, ⟨15, true, (441771/1000000)⟩, ⟨45, false, (648187/1000000)⟩, ⟨128, true, (28519/100000)⟩, ⟨123, true, (305957/1000000)⟩, ⟨256, true, (281761/1000000)⟩, ⟨127, true, (283139/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 42, 43, 45, 49, 50, 51, 52, 53, 55, 58, 61, 63, 66, 68, 69, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 96, [39, 61, 8, 62, 17], ⟨457, true, (26387/250000)⟩⟩, ⟨.polynomial 97, [22, 67, 43, 46, 57], ⟨125, true, (114643/250000)⟩⟩, ⟨.polynomial 120, [5, 46, 13, 71, 59], ⟨168, true, (7501/50000)⟩⟩, ⟨.polynomial 18, [48, 44, 72, 71, 54], ⟨136, true, (43229/250000)⟩⟩, ⟨.polynomial 121, [73, 35, 51, 62, 16], ⟨129, true, (7231/50000)⟩⟩, ⟨.polynomial 20, [71, 63, 1, 65, 45], ⟨139, true, (39061/250000)⟩⟩, ⟨.polynomial 122, [31, 38, 34, 76, 32], ⟨279, true, (66333/250000)⟩⟩, ⟨.polynomial 71, [37, 68, 36, 69, 23], ⟨167, true, (45689/250000)⟩⟩]
def state93 : List Endpoint := [⟨167, true, (45689/250000)⟩, ⟨279, true, (66333/250000)⟩, ⟨139, true, (39061/250000)⟩, ⟨129, true, (7231/50000)⟩, ⟨136, true, (43229/250000)⟩, ⟨168, true, (7501/50000)⟩, ⟨125, true, (114643/250000)⟩, ⟨457, true, (26387/250000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 90, [10, 39, 36, 70, 23], ⟨479, true, (132361/1000000)⟩⟩, ⟨.polynomial 23, [19, 11, 74, 16, 79, 85, 52], ⟨237, true, (185649/1000000)⟩⟩, ⟨.polynomial 123, [79, 38, 68, 35, 5, 39, 25], ⟨269, true, (20629/125000)⟩⟩, ⟨.polynomial 27, [50, 83, 52, 24, 19, 84, 65], ⟨156, true, (15429/62500)⟩⟩, ⟨.polynomial 115, [51, 40, 74, 25, 11, 85, 66], ⟨157, true, (7737/50000)⟩⟩, ⟨.polynomial 29, [54, 83, 74, 11, 75, 59, 25], ⟨245, true, (2049/5000)⟩⟩, ⟨.polynomial 112, [91, 2, 59, 88, 35, 51, 70], ⟨256, true, (291469/1000000)⟩⟩, ⟨.polynomial 91, [92, 2, 53, 85, 36, 80, 41], ⟨123, true, (81077/250000)⟩⟩]
def state94 : List Endpoint := [⟨123, true, (81077/250000)⟩, ⟨256, true, (291469/1000000)⟩, ⟨245, true, (2049/5000)⟩, ⟨157, true, (7737/50000)⟩, ⟨156, true, (15429/62500)⟩, ⟨269, true, (20629/125000)⟩, ⟨237, true, (185649/1000000)⟩, ⟨479, true, (132361/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 73, [93, 48, 35, 86, 36, 81, 42], ⟨239, true, (370689/1000000)⟩⟩, ⟨.polynomial 74, [24, 49, 31, 87, 37, 16, 67], ⟨57, true, (81147/500000)⟩⟩, ⟨.polynomial 124, [95, 15, 89, 21, 93, 87, 52], ⟨28, true, (49299/500000)⟩⟩, ⟨.polynomial 77, [37, 77, 82, 22, 32, 60, 73], ⟨156, true, (253561/1000000)⟩⟩, ⟨.polynomial 38, [26, 92, 9], ⟨29, true, (382333/1000000)⟩⟩, ⟨.polynomial 39, [26, 93, 57], ⟨39, true, (541191/1000000)⟩⟩, ⟨.polynomial 125, [24, 4, 21], ⟨45, true, (464571/1000000)⟩⟩, ⟨.polynomial 84, [77, 36, 71], ⟨45, false, (80359/125000)⟩⟩]
def state95 : List Endpoint := [⟨45, false, (80359/125000)⟩, ⟨45, true, (464571/1000000)⟩, ⟨39, true, (541191/1000000)⟩, ⟨29, true, (382333/1000000)⟩, ⟨156, true, (253561/1000000)⟩, ⟨28, true, (49299/500000)⟩, ⟨57, true, (81147/500000)⟩, ⟨239, true, (370689/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨45, false, (80359/125000)⟩, ⟨45, true, (464571/1000000)⟩, ⟨39, true, (541191/1000000)⟩, ⟨29, true, (382333/1000000)⟩, ⟨156, true, (253561/1000000)⟩, ⟨28, true, (49299/500000)⟩, ⟨57, true, (81147/500000)⟩, ⟨239, true, (370689/1000000)⟩, ⟨123, true, (81077/250000)⟩, ⟨256, true, (291469/1000000)⟩, ⟨245, true, (2049/5000)⟩, ⟨157, true, (7737/50000)⟩, ⟨269, true, (20629/125000)⟩, ⟨237, true, (185649/1000000)⟩, ⟨479, true, (132361/1000000)⟩, ⟨167, true, (45689/250000)⟩, ⟨279, true, (66333/250000)⟩, ⟨139, true, (39061/250000)⟩, ⟨129, true, (7231/50000)⟩, ⟨457, true, (26387/250000)⟩, ⟨247, true, (18199/100000)⟩, ⟨248, true, (100131/1000000)⟩, ⟨47, true, (196729/1000000)⟩, ⟨16, true, (12869/125000)⟩, ⟨46, true, (216161/1000000)⟩, ⟨26, true, (124301/1000000)⟩, ⟨24, true, (236007/1000000)⟩, ⟨258, true, (44793/125000)⟩, ⟨59, true, (222729/500000)⟩, ⟨14, true, (22281/31250)⟩, ⟨579, false, (271647/1000000)⟩, ⟨37, true, (68941/250000)⟩, ⟨679, true, (27701/125000)⟩, ⟨79, true, (13713/31250)⟩, ⟨67, true, (56571/500000)⟩, ⟨17, true, (399247/1000000)⟩, ⟨79, false, (248691/500000)⟩, ⟨567, true, (24411/200000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 30, 31, 33, 37, 46, 47, 48, 51, 52, 53, 54, 57, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 40, [44, 24, 23], ⟨146, false, (108469/250000)⟩⟩, ⟨.polynomial 41, [45, 23, 52], ⟨17, false, (23163/50000)⟩⟩, ⟨.polynomial 102, [24, 35, 16], ⟨49, true, (383953/500000)⟩⟩, ⟨.polynomial 102, [25, 46, 36], ⟨479, false, (40757/200000)⟩⟩, ⟨.polynomial 42, [67, 27, 8], ⟨15, true, (449513/1000000)⟩⟩, ⟨.polynomial 118, [11, 41, 35], ⟨59, false, (121347/200000)⟩⟩, ⟨.polynomial 47, [19, 65, 60], ⟨235, true, (371649/1000000)⟩⟩, ⟨.polynomial 119, [27, 23, 21], ⟨249, true, (579683/1000000)⟩⟩]
def state96 : List Endpoint := [⟨249, true, (579683/1000000)⟩, ⟨235, true, (371649/1000000)⟩, ⟨59, false, (121347/200000)⟩, ⟨15, true, (449513/1000000)⟩, ⟨479, false, (40757/200000)⟩, ⟨49, true, (383953/500000)⟩, ⟨17, false, (23163/50000)⟩, ⟨146, false, (108469/250000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 104, [27, 58, 45], ⟨456, true, (320603/1000000)⟩⟩, ⟨.polynomial 50, [60, 59, 24], ⟨146, true, (92189/250000)⟩⟩, ⟨.polynomial 51, [60, 24, 42], ⟨469, true, (446969/1000000)⟩⟩, ⟨.polynomial 52, [4, 52], ⟨234, true, (7561/62500)⟩⟩, ⟨.polynomial 53, [3, 11], ⟨145, true, (46157/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [59, 71, 36, 38, 15, 20, 30], ⟨369, true, (57957/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [60, 72, 37, 39, 20, 73, 25], ⟨567, true, (15697/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [15, 34, 21, 37, 20, 36, 42], ⟨278, true, (178471/1000000)⟩⟩]
def state97 : List Endpoint := [⟨278, true, (178471/1000000)⟩, ⟨567, true, (15697/125000)⟩, ⟨369, true, (57957/200000)⟩, ⟨145, true, (46157/250000)⟩, ⟨234, true, (7561/62500)⟩, ⟨469, true, (446969/1000000)⟩, ⟨146, true, (92189/250000)⟩, ⟨456, true, (320603/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [60, 6, 39, 40, 44, 68, 65], ⟨569, true, (132803/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [61, 68, 52, 39, 60, 79], ⟨79, false, (246041/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [62, 69, 53, 40, 19, 5], ⟨457, true, (52807/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 70, 54, 41, 47, 71, 68], ⟨579, true, (136531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [63, 34, 53, 42, 46, 23], ⟨27, true, (106501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [15, 4, 82, 84, 47, 31, 13], ⟨246, true, (78831/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,4, false⟩, [20, 37, 56, 45, 51, 44], ⟨46, true, (217853/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [5, 55, 84, 57, 2, 26], ⟨26, true, (128163/1000000)⟩⟩]
def state98 : List Endpoint := [⟨26, true, (128163/1000000)⟩, ⟨46, true, (217853/1000000)⟩, ⟨246, true, (78831/250000)⟩, ⟨27, true, (106501/500000)⟩, ⟨579, true, (136531/1000000)⟩, ⟨457, true, (52807/500000)⟩, ⟨79, false, (246041/500000)⟩, ⟨569, true, (132803/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [6, 56, 85, 58, 55, 26], ⟨36, true, (3531/20000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 4,9, true⟩, [7, 57, 86, 59, 68, 21], ⟨469, false, (263117/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 80, 85, 39, 44, 43, 75], ⟨179, true, (53593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [68, 8, 86, 47, 3, 4, 90], ⟨67, true, (11521/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [69, 9, 87, 48, 31, 25, 56], ⟨79, true, (9019/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [70, 10, 88, 49, 41, 18, 12], ⟨679, true, (114779/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, false⟩, [29, 45, 80, 81, 59, 7], ⟨47, true, (199523/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [30, 46, 81, 82, 31, 26, 94], ⟨57, false, (250991/1000000)⟩⟩]
def state99 : List Endpoint := [⟨57, false, (250991/1000000)⟩, ⟨47, true, (199523/1000000)⟩, ⟨679, true, (114779/500000)⟩, ⟨79, true, (9019/20000)⟩, ⟨67, true, (11521/100000)⟩, ⟨179, true, (53593/500000)⟩, ⟨469, false, (263117/500000)⟩, ⟨36, true, (3531/20000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨57, false, (250991/1000000)⟩, ⟨47, true, (199523/1000000)⟩, ⟨679, true, (114779/500000)⟩, ⟨79, true, (9019/20000)⟩, ⟨67, true, (11521/100000)⟩, ⟨179, true, (53593/500000)⟩, ⟨469, false, (263117/500000)⟩, ⟨36, true, (3531/20000)⟩, ⟨26, true, (128163/1000000)⟩, ⟨46, true, (217853/1000000)⟩, ⟨246, true, (78831/250000)⟩, ⟨579, true, (136531/1000000)⟩, ⟨79, false, (246041/500000)⟩, ⟨569, true, (132803/500000)⟩, ⟨278, true, (178471/1000000)⟩, ⟨567, true, (15697/125000)⟩, ⟨369, true, (57957/200000)⟩, ⟨145, true, (46157/250000)⟩, ⟨234, true, (7561/62500)⟩, ⟨146, true, (92189/250000)⟩, ⟨456, true, (320603/1000000)⟩, ⟨235, true, (371649/1000000)⟩, ⟨15, true, (449513/1000000)⟩, ⟨146, false, (108469/250000)⟩, ⟨45, false, (80359/125000)⟩, ⟨39, true, (541191/1000000)⟩, ⟨123, true, (81077/250000)⟩, ⟨256, true, (291469/1000000)⟩, ⟨245, true, (2049/5000)⟩, ⟨269, true, (20629/125000)⟩, ⟨479, true, (132361/1000000)⟩, ⟨167, true, (45689/250000)⟩, ⟨16, true, (12869/125000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 31, 32, 34, 40, 41, 42, 44, 46, 47, 55, 70, 71, 72, 75, 76, 77, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [23, 31, 41, 42, 17, 20], ⟨457, true, (54147/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [24, 32, 42, 43, 7, 40], ⟨679, false, (280707/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,3, false⟩, [8, 4, 32, 43, 55, 9, 27], ⟨37, true, (14369/50000)⟩⟩, ⟨.polynomial 57, [7, 44], ⟨14, true, (35753/50000)⟩⟩, ⟨.polynomial 81, [12, 36, 52], ⟨12, true, (64823/200000)⟩⟩, ⟨.polynomial 82, [13, 56, 34], ⟨29, true, (77239/200000)⟩⟩, ⟨.polynomial 59, [13, 57, 22], ⟨39, true, (111867/200000)⟩⟩, ⟨.polynomial 0, [44, 16, 39], ⟨146, false, (54023/125000)⟩⟩]
def state100 : List Endpoint := [⟨146, false, (54023/125000)⟩, ⟨39, true, (111867/200000)⟩, ⟨29, true, (77239/200000)⟩, ⟨12, true, (64823/200000)⟩, ⟨14, true, (35753/50000)⟩, ⟨37, true, (14369/50000)⟩, ⟨679, false, (280707/1000000)⟩, ⟨457, true, (54147/500000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 61, [45, 9, 50], ⟨17, false, (230233/500000)⟩⟩, ⟨.polynomial 94, [10, 12, 39], ⟨49, true, (391417/500000)⟩⟩, ⟨.polynomial 2, [62, 61, 23], ⟨59, true, (225803/500000)⟩⟩, ⟨.polynomial 114, [2, 43, 15], ⟨167, false, (3786/15625)⟩⟩, ⟨.polynomial 65, [61, 26, 52], ⟨258, true, (364471/1000000)⟩⟩, ⟨.polynomial 66, [12, 54, 28], ⟨456, true, (32687/100000)⟩⟩, ⟨.polynomial 126, [55, 44, 16], ⟨469, true, (454919/1000000)⟩⟩, ⟨.polynomial 3, [69, 11, 10, 68, 53], ⟨24, true, (47937/200000)⟩⟩]
def state101 : List Endpoint := [⟨24, true, (47937/200000)⟩, ⟨469, true, (454919/1000000)⟩, ⟨456, true, (32687/100000)⟩, ⟨258, true, (364471/1000000)⟩, ⟨167, false, (3786/15625)⟩, ⟨59, true, (225803/500000)⟩, ⟨49, true, (391417/500000)⟩, ⟨17, false, (230233/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 127, [0, 19, 10, 17, 52], ⟨27, true, (220581/1000000)⟩⟩, ⟨.polynomial 88, [0, 68, 11, 21, 29], ⟨26, true, (132107/1000000)⟩⟩, ⟨.polynomial 110, [15, 69, 11, 22, 30], ⟨36, true, (46317/250000)⟩⟩, ⟨.polynomial 68, [15, 23, 20, 51, 10], ⟨46, true, (223519/1000000)⟩⟩, ⟨.polynomial 13, [16, 61, 0, 62, 12], ⟨47, true, (201969/1000000)⟩⟩, ⟨.polynomial 111, [39, 64, 49, 67, 54], ⟨248, true, (13119/125000)⟩⟩, ⟨.polynomial 96, [39, 63, 8, 64, 14], ⟨457, true, (110067/1000000)⟩⟩, ⟨.polynomial 97, [18, 68, 45, 49, 61], ⟨125, true, (481/1000)⟩⟩]
def state102 : List Endpoint := [⟨125, true, (481/1000)⟩, ⟨457, true, (110067/1000000)⟩, ⟨248, true, (13119/125000)⟩, ⟨47, true, (201969/1000000)⟩, ⟨46, true, (223519/1000000)⟩, ⟨36, true, (46317/250000)⟩, ⟨26, true, (132107/1000000)⟩, ⟨27, true, (220581/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨125, true, (481/1000)⟩, ⟨457, true, (110067/1000000)⟩, ⟨248, true, (13119/125000)⟩, ⟨47, true, (201969/1000000)⟩, ⟨46, true, (223519/1000000)⟩, ⟨36, true, (46317/250000)⟩, ⟨26, true, (132107/1000000)⟩, ⟨27, true, (220581/1000000)⟩, ⟨24, true, (47937/200000)⟩, ⟨469, true, (454919/1000000)⟩, ⟨258, true, (364471/1000000)⟩, ⟨167, false, (3786/15625)⟩, ⟨59, true, (225803/500000)⟩, ⟨49, true, (391417/500000)⟩, ⟨17, false, (230233/500000)⟩, ⟨146, false, (54023/125000)⟩, ⟨39, true, (111867/200000)⟩, ⟨29, true, (77239/200000)⟩, ⟨14, true, (35753/50000)⟩, ⟨679, false, (280707/1000000)⟩, ⟨57, false, (250991/1000000)⟩, ⟨79, true, (9019/20000)⟩, ⟨67, true, (11521/100000)⟩, ⟨179, true, (53593/500000)⟩, ⟨469, false, (263117/500000)⟩, ⟨246, true, (78831/250000)⟩, ⟨579, true, (136531/1000000)⟩, ⟨369, true, (57957/200000)⟩, ⟨146, true, (92189/250000)⟩, ⟨235, true, (371649/1000000)⟩, ⟨45, false, (80359/125000)⟩, ⟨123, true, (81077/250000)⟩, ⟨256, true, (291469/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 27, 28, 29, 30, 34, 35, 40, 43, 45, 48, 50, 51, 58, 59, 63, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 18, [31, 28, 41, 40, 34], ⟨136, true, (183321/1000000)⟩⟩, ⟨.polynomial 128, [5, 36, 45, 29, 25], ⟨16, true, (104671/1000000)⟩⟩, ⟨.polynomial 129, [27, 37, 43, 11, 17], ⟨269, true, (33149/200000)⟩⟩, ⟨.polynomial 122, [10, 29, 24, 45, 23], ⟨279, true, (287079/1000000)⟩⟩, ⟨.polynomial 90, [7, 27, 25, 41, 18], ⟨479, true, (138091/1000000)⟩⟩, ⟨.polynomial 130, [27, 0, 26, 41, 24], ⟨47, true, (103039/500000)⟩⟩, ⟨.polynomial 131, [3, 29, 2, 41, 25], ⟨129, true, (158399/1000000)⟩⟩, ⟨.polynomial 23, [36, 1, 45, 15, 49, 52, 37], ⟨237, true, (48683/250000)⟩⟩]
def state103 : List Endpoint := [⟨237, true, (48683/250000)⟩, ⟨129, true, (158399/1000000)⟩, ⟨47, true, (103039/500000)⟩, ⟨479, true, (138091/1000000)⟩, ⟨279, true, (287079/1000000)⟩, ⟨269, true, (33149/200000)⟩, ⟨16, true, (104671/1000000)⟩, ⟨136, true, (183321/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 123, [49, 29, 43, 15, 1, 30, 22], ⟨269, true, (8763/50000)⟩⟩, ⟨.polynomial 29, [37, 51, 45, 9, 46, 41, 20], ⟨245, true, (438019/1000000)⟩⟩, ⟨.polynomial 73, [56, 36, 26, 52, 27, 48, 30], ⟨239, true, (400937/1000000)⟩⟩, ⟨.polynomial 74, [19, 37, 24, 53, 28, 12, 44], ⟨57, true, (84447/500000)⟩⟩, ⟨.polynomial 78, [18, 10, 53], ⟨12, true, (164889/500000)⟩⟩, ⟨.polynomial 38, [19, 57, 4], ⟨29, true, (400367/1000000)⟩⟩, ⟨.polynomial 132, [19, 12, 13], ⟨13, true, (23663/50000)⟩⟩, ⟨.polynomial 39, [20, 59, 42], ⟨39, true, (568053/1000000)⟩⟩]
def state104 : List Endpoint := [⟨39, true, (568053/1000000)⟩, ⟨13, true, (23663/50000)⟩, ⟨29, true, (400367/1000000)⟩, ⟨12, true, (164889/500000)⟩, ⟨57, true, (84447/500000)⟩, ⟨239, true, (400937/1000000)⟩, ⟨245, true, (438019/1000000)⟩, ⟨269, true, (8763/50000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨39, true, (568053/1000000)⟩, ⟨13, true, (23663/50000)⟩, ⟨29, true, (400367/1000000)⟩, ⟨12, true, (164889/500000)⟩, ⟨57, true, (84447/500000)⟩, ⟨239, true, (400937/1000000)⟩, ⟨245, true, (438019/1000000)⟩, ⟨237, true, (48683/250000)⟩, ⟨47, true, (103039/500000)⟩, ⟨479, true, (138091/1000000)⟩, ⟨457, true, (110067/1000000)⟩, ⟨248, true, (13119/125000)⟩, ⟨258, true, (364471/1000000)⟩, ⟨59, true, (225803/500000)⟩, ⟨14, true, (35753/50000)⟩, ⟨79, true, (9019/20000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 17, 18, 26, 28, 34, 37, 54, 55, 58, 59] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 125, [8, 4, 10], ⟨45, true, (485039/1000000)⟩⟩, ⟨.polynomial 102, [9, 16, 10], ⟨49, true, (795119/1000000)⟩⟩, ⟨.polynomial 47, [9, 20, 18], ⟨235, true, (95183/250000)⟩⟩]
def state105 : List Endpoint := [⟨235, true, (95183/250000)⟩, ⟨49, true, (795119/1000000)⟩, ⟨45, true, (485039/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-400367/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-164889/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-568053/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-23663/50000),[])]
def factor4 : Polynomial := [((514961/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-795119/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-35753/50000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-225803/500000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-95183/250000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-400937/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-13119/125000),[])]
def factor12 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-364471/1000000),[])]
def factor13 : Polynomial := [((561981/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (400367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((400367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (164889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((164889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (568053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((568053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (23663/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((23663/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (485039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((485039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (795119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((795119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (35753/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((35753/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (225803/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((225803/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (95183/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((95183/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (400937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((400937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (13119/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((13119/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (364471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((364471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (438019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((438019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(32287/200000)), ((437959/1000000),(237779/500000)), ((52431/62500),(220/251)), ((23343/55000),(617677/1000000)), ((638747/1000000),(11409/15625)), ((167713/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((84501/100000),1), ((212069/1000000),(31657/55000)), ((31/251),(67607/250000)), ((955789/1000000),1)]

def box0 : Box := [((31/251),(173947/1000000)), ((437959/1000000),(31657/55000)), ((628509/1000000),(220/251)), ((23343/55000),(5391/6250)), ((529671/1000000),(220/251)), ((696453/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(61949/250000)⟩, ⟨1,0,false,(303547/1000000)⟩, ⟨1,1,true,(437959/1000000)⟩, ⟨1,5,true,(696453/1000000)⟩, ⟨2,2,true,(564771/1000000)⟩, ⟨3,2,true,(628509/1000000)⟩, ⟨4,3,false,(5391/6250)⟩, ⟨5,0,false,(173947/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(32287/200000)), ((437959/1000000),(495763/1000000)), ((628509/1000000),(220/251)), ((23343/55000),(391191/500000)), ((638747/1000000),(220/251)), ((167713/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((212069/1000000),(31657/55000)), ((31/251),(67607/250000)), ((955789/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,false,(391191/500000)⟩, ⟨5,12,false,(67607/250000)⟩, ⟨5,13,true,(955789/1000000)⟩, ⟨6,0,false,(32287/200000)⟩, ⟨6,5,true,(167713/200000)⟩, ⟨7,4,true,(638747/1000000)⟩, ⟨8,11,true,(212069/1000000)⟩, ⟨9,1,false,(495763/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨9,2,true,(818691/1000000)⟩, ⟨10,1,false,(237779/500000)⟩, ⟨10,2,true,(52431/62500)⟩, ⟨11,10,true,(724447/1000000)⟩, ⟨12,10,true,(84501/100000)⟩, ⟨13,3,false,(617677/1000000)⟩, ⟨13,4,false,(11409/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor14.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor14 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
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
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  exact coordinate_false p hbox hs hstate105


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rppmpp
