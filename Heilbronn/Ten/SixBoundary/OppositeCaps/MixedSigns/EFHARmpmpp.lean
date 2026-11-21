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

/-! The scalar contradiction of the HA/EF route Rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmpp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb22 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,1) false) :: tb15
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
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
    cap_seed hs (4,5,1) true (5604117/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((5604117/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) true (276011681/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 1 6 true
              [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5])] ((276011681/787512500))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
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
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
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
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(1,[12, 168]), (-1,[16, 128]), (-1,[18, 126])]]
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
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (3,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (8,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (9,5,4,3,0) false (351649/250000)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 9 2 4 1 7
def clause : Clause := [[(-1,[124, 79]), (-1,[147, 29]), (1,[127, 49]), (-1,[247, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (1,[123, 57]), (-1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.quad (0,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 8 0 3 5 9
def clause : Clause := [[(1,[35, 289]), (-1,[359, 28]), (-1,[59, 238]), (-1,[39, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 9 0 2 3 5
def clause : Clause := [[(-1,[23, 459]), (-1,[235, 49]), (1,[35, 249]), (-1,[25, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (2,7,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (1,[167, 29]), (-1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (1,[168, 29]), (-1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [[(-1,[23, 167]), (-1,[123, 67]), (1,[13, 267]), (-1,[12, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 2 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 2 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 0 false (38/125) (351/1000) (531/1000) (351649/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,0) false (531/1000) (3905302593403/13805000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,3,0) false (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 3 0 true
              [(1,[0, 2]), (-1,[2, 3]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,6,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by
      have h := p.upper_area.1
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 60, 43], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [13, 63, 61], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 2, [76, 65, 74, 69, 19], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 3, [70, 63, 69, 65, 15], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 4, [78, 51, 76, 55, 25], ⟨123, true, (160407/1000000)⟩⟩, ⟨.polynomial 5, [79, 49, 74, 56, 26], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [78, 51, 76, 53, 27], ⟨128, true, (160407/1000000)⟩⟩, ⟨.polynomial 7, [75, 40, 72, 47, 13], ⟨48, true, (1736/15625)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (1736/15625)⟩, ⟨128, true, (160407/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨123, true, (160407/1000000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (32903/125000)⟩, ⟨156, false, (47399/100000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 39, 56, 42, 10], ⟨247, true, (63581/500000)⟩⟩, ⟨.polynomial 9, [51, 40, 50, 43, 11], ⟨347, true, (9419/100000)⟩⟩, ⟨.polynomial 10, [51, 43, 50, 45, 16], ⟨148, true, (14253/100000)⟩⟩, ⟨.polynomial 11, [8, 48, 78, 57, 21], ⟨57, true, (12241/125000)⟩⟩, ⟨.polynomial 12, [9, 44, 73, 61, 27], ⟨259, true, (148291/1000000)⟩⟩, ⟨.polynomial 13, [60, 50, 59, 51, 23], ⟨157, true, (109031/1000000)⟩⟩, ⟨.polynomial 14, [80, 57, 74, 9, 34], ⟨136, true, (94287/1000000)⟩⟩, ⟨.polynomial 15, [79, 58, 75, 63, 35], ⟨146, true, (163771/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (163771/1000000)⟩, ⟨136, true, (94287/1000000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨259, true, (148291/1000000)⟩, ⟨57, true, (12241/125000)⟩, ⟨148, true, (14253/100000)⟩, ⟨347, true, (9419/100000)⟩, ⟨247, true, (63581/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 47, 75, 64, 30], ⟨127, true, (106937/500000)⟩⟩, ⟨.polynomial 17, [80, 60, 77, 64, 37], ⟨156, true, (3391/25000)⟩⟩, ⟨.polynomial 18, [78, 11, 76, 61, 38], ⟨168, true, (94287/1000000)⟩⟩, ⟨.polynomial 19, [67, 43, 62, 49, 20], ⟨129, true, (102567/1000000)⟩⟩, ⟨.polynomial 20, [58, 44, 5, 47, 18], ⟨139, true, (15303/125000)⟩⟩, ⟨.polynomial 21, [6, 82, 45, 88, 0, 83, 33], ⟨369, true, (26349/200000)⟩⟩, ⟨.polynomial 22, [71, 82, 57, 93, 70, 84, 29], ⟨46, true, (2887/25000)⟩⟩, ⟨.polynomial 23, [54, 68, 52, 70, 12, 69, 31], ⟨178, true, (104409/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (104409/1000000)⟩, ⟨46, true, (2887/25000)⟩, ⟨369, true, (26349/200000)⟩, ⟨139, true, (15303/125000)⟩, ⟨129, true, (102567/1000000)⟩, ⟨168, true, (94287/1000000)⟩, ⟨156, true, (3391/25000)⟩, ⟨127, true, (106937/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 4, 78, 71, 85, 67, 44], ⟨569, true, (9853/62500)⟩⟩, ⟨.polynomial 25, [81, 5, 78, 68, 79, 8, 45], ⟨679, true, (127769/1000000)⟩⟩, ⟨.polynomial 26, [81, 6, 78, 69, 80, 19, 46], ⟨689, true, (14537/125000)⟩⟩, ⟨.polynomial 27, [91, 64, 58, 94, 86, 69, 32], ⟨47, true, (125117/1000000)⟩⟩, ⟨.polynomial 28, [87, 64, 4, 95, 86, 65, 33], ⟨78, true, (122301/1000000)⟩⟩, ⟨.polynomial 29, [80, 60, 66, 77, 75, 70, 31], ⟨237, true, (25097/125000)⟩⟩, ⟨.polynomial 30, [76, 19, 56, 78, 75, 61, 32], ⟨278, true, (15091/100000)⟩⟩, ⟨.polynomial 31, [77, 61, 56, 79, 18, 62, 33], ⟨279, true, (120879/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (120879/1000000)⟩, ⟨278, true, (15091/100000)⟩, ⟨237, true, (25097/125000)⟩, ⟨78, true, (122301/1000000)⟩, ⟨47, true, (125117/1000000)⟩, ⟨689, true, (14537/125000)⟩, ⟨679, true, (127769/1000000)⟩, ⟨569, true, (9853/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 14, 83, 92, 99, 75, 53], ⟨136, true, (31819/250000)⟩⟩, ⟨.polynomial 33, [29, 87, 11], ⟨39, true, (67739/200000)⟩⟩, ⟨.polynomial 34, [6, 22, 68], ⟨45, true, (63209/200000)⟩⟩, ⟨.polynomial 35, [12, 95, 19], ⟨14, true, (372251/1000000)⟩⟩, ⟨.polynomial 36, [98, 96, 18], ⟨15, true, (8041/25000)⟩⟩, ⟨.polynomial 37, [99, 91, 12], ⟨59, true, (10739/31250)⟩⟩, ⟨.polynomial 38, [26, 9, 64], ⟨58, true, (313229/1000000)⟩⟩, ⟨.polynomial 39, [99, 94, 20], ⟨18, true, (280287/1000000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (280287/1000000)⟩, ⟨58, true, (313229/1000000)⟩, ⟨59, true, (10739/31250)⟩, ⟨15, true, (8041/25000)⟩, ⟨14, true, (372251/1000000)⟩, ⟨45, true, (63209/200000)⟩, ⟨39, true, (67739/200000)⟩, ⟨136, true, (31819/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨18, true, (280287/1000000)⟩, ⟨58, true, (313229/1000000)⟩, ⟨59, true, (10739/31250)⟩, ⟨15, true, (8041/25000)⟩, ⟨14, true, (372251/1000000)⟩, ⟨45, true, (63209/200000)⟩, ⟨39, true, (67739/200000)⟩, ⟨136, true, (31819/250000)⟩, ⟨279, true, (120879/1000000)⟩, ⟨278, true, (15091/100000)⟩, ⟨237, true, (25097/125000)⟩, ⟨689, true, (14537/125000)⟩, ⟨679, true, (127769/1000000)⟩, ⟨46, true, (2887/25000)⟩, ⟨139, true, (15303/125000)⟩, ⟨129, true, (102567/1000000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨57, true, (12241/125000)⟩, ⟨347, true, (9419/100000)⟩, ⟨247, true, (63581/500000)⟩, ⟨48, true, (1736/15625)⟩, ⟨239, true, (125347/1000000)⟩, ⟨25, true, (32903/125000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 19, 20, 26, 28, 30, 31, 32, 34, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 90, 94, 95, 96, 97, 100, 102, 107, 108, 109, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [69, 67, 12], ⟨79, true, (313769/1000000)⟩⟩, ⟨.polynomial 41, [69, 68, 12], ⟨89, true, (37787/125000)⟩⟩, ⟨.polynomial 42, [12, 65, 58], ⟨235, true, (48347/125000)⟩⟩, ⟨.polynomial 43, [22, 66, 58], ⟨245, true, (156581/500000)⟩⟩, ⟨.polynomial 44, [67, 13, 52], ⟨258, true, (33691/100000)⟩⟩, ⟨.polynomial 45, [60, 57, 21], ⟨145, true, (295031/1000000)⟩⟩, ⟨.polynomial 46, [8, 48], ⟨259, true, (150297/1000000)⟩⟩, ⟨.polynomial 47, [5, 49], ⟨289, true, (132211/1000000)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (132211/1000000)⟩, ⟨259, true, (150297/1000000)⟩, ⟨145, true, (295031/1000000)⟩, ⟨258, true, (33691/100000)⟩, ⟨245, true, (156581/500000)⟩, ⟨235, true, (48347/125000)⟩, ⟨89, true, (37787/125000)⟩, ⟨79, true, (313769/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 49, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 50, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,3, true⟩, [54, 73, 82, 88, 91, 51], ⟨36, false, (178397/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [55, 74, 83, 89, 85, 9, 69], ⟨356, true, (4481/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [56, 75, 84, 90, 19, 34, 27], ⟨369, true, (84729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [57, 76, 85, 91, 18, 79], ⟨146, true, (183781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [58, 77, 86, 92, 18, 79], ⟨156, true, (144789/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (144789/1000000)⟩, ⟨146, true, (183781/1000000)⟩, ⟨369, true, (84729/500000)⟩, ⟨356, true, (4481/10000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [59, 78, 87, 93, 18, 9, 65], ⟨569, true, (79539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [60, 79, 88, 94, 16, 25, 63], ⟨679, true, (73177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [61, 80, 89, 95, 16, 10, 63], ⟨689, true, (36581/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [53, 2, 86, 91, 92, 25], ⟨36, true, (61181/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,5, true⟩, [54, 3, 87, 92, 58, 9], ⟨456, false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [55, 4, 88, 93, 58, 15, 72], ⟨146, false, (486101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [56, 5, 89, 94, 57, 71], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [56, 79, 86, 33, 100, 3, 95], ⟨67, true, (48313/500000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (48313/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (486101/1000000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, true, (61181/500000)⟩, ⟨689, true, (36581/250000)⟩, ⟨679, true, (73177/500000)⟩, ⟨569, true, (79539/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [57, 80, 87, 34, 39, 38, 73], ⟨179, true, (19563/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [56, 80, 88, 44, 87, 10, 9], ⟨167, true, (5739/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 42, 78, 81, 105, 48, 104], ⟨27, true, (6171/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 43, 79, 82, 47, 28, 27], ⟨78, true, (21621/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [53, 44, 80, 83, 24, 93], ⟨247, true, (66427/500000)⟩⟩, ⟨.polynomial 51, [26, 56], ⟨239, true, (57329/250000)⟩⟩, ⟨.polynomial 52, [25, 54], ⟨289, true, (210677/1000000)⟩⟩, ⟨.polynomial 53, [33, 70], ⟨359, true, (138589/1000000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (138589/1000000)⟩, ⟨289, true, (210677/1000000)⟩, ⟨239, true, (57329/250000)⟩, ⟨247, true, (66427/500000)⟩, ⟨78, true, (21621/125000)⟩, ⟨27, true, (6171/31250)⟩, ⟨167, true, (5739/50000)⟩, ⟨179, true, (19563/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [12, 103, 39], ⟨13, true, (171319/500000)⟩⟩, ⟨.polynomial 55, [13, 100, 19], ⟨39, true, (19241/50000)⟩⟩, ⟨.polynomial 56, [47, 105, 19], ⟨14, true, (392261/1000000)⟩⟩, ⟨.polynomial 57, [52, 7, 83], ⟨58, true, (45487/125000)⟩⟩, ⟨.polynomial 58, [108, 103, 19], ⟨59, true, (172539/500000)⟩⟩, ⟨.polynomial 59, [108, 13, 11], ⟨17, true, (152203/500000)⟩⟩, ⟨.polynomial 60, [14, 105, 20], ⟨79, true, (16799/50000)⟩⟩, ⟨.polynomial 61, [107, 106, 20], ⟨89, true, (83081/250000)⟩⟩]
def state9 : List Endpoint := [⟨89, true, (83081/250000)⟩, ⟨79, true, (16799/50000)⟩, ⟨17, true, (152203/500000)⟩, ⟨59, true, (172539/500000)⟩, ⟨58, true, (45487/125000)⟩, ⟨14, true, (392261/1000000)⟩, ⟨39, true, (19241/50000)⟩, ⟨13, true, (171319/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨89, true, (83081/250000)⟩, ⟨79, true, (16799/50000)⟩, ⟨17, true, (152203/500000)⟩, ⟨59, true, (172539/500000)⟩, ⟨58, true, (45487/125000)⟩, ⟨14, true, (392261/1000000)⟩, ⟨39, true, (19241/50000)⟩, ⟨13, true, (171319/500000)⟩, ⟨359, true, (138589/1000000)⟩, ⟨289, true, (210677/1000000)⟩, ⟨239, true, (57329/250000)⟩, ⟨247, true, (66427/500000)⟩, ⟨78, true, (21621/125000)⟩, ⟨27, true, (6171/31250)⟩, ⟨179, true, (19563/200000)⟩, ⟨67, true, (48313/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (486101/1000000)⟩, ⟨456, false, (53063/100000)⟩, ⟨689, true, (36581/250000)⟩, ⟨369, true, (84729/500000)⟩, ⟨356, true, (4481/10000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, true, (295031/1000000)⟩, ⟨258, true, (33691/100000)⟩, ⟨235, true, (48347/125000)⟩, ⟨45, true, (63209/200000)⟩, ⟨136, true, (31819/250000)⟩, ⟨237, true, (25097/125000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 26, 27, 28, 29, 30, 31, 34, 35, 37, 45, 47, 50, 56, 58, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 62, [11, 70, 62], ⟨245, true, (159427/500000)⟩⟩, ⟨.polynomial 63, [85, 6, 84, 80, 50], ⟨24, true, (174861/1000000)⟩⟩, ⟨.polynomial 64, [80, 76, 8, 79, 46], ⟨36, true, (64431/500000)⟩⟩, ⟨.polynomial 65, [80, 3, 7, 77, 47], ⟨68, true, (19621/200000)⟩⟩, ⟨.polynomial 7, [83, 65, 33, 70, 43], ⟨48, true, (118429/1000000)⟩⟩, ⟨.polynomial 8, [4, 64, 77, 67, 40], ⟨247, true, (133803/1000000)⟩⟩, ⟨.polynomial 10, [73, 67, 72, 32, 45], ⟨148, true, (1457/10000)⟩⟩, ⟨.polynomial 15, [12, 76, 83, 79, 59], ⟨146, true, (7523/40000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (7523/40000)⟩, ⟨148, true, (1457/10000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨48, true, (118429/1000000)⟩, ⟨68, true, (19621/200000)⟩, ⟨36, true, (64431/500000)⟩, ⟨24, true, (174861/1000000)⟩, ⟨245, true, (159427/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 66, [13, 65, 83, 34, 53], ⟨149, true, (96847/1000000)⟩⟩, ⟨.polynomial 19, [81, 64, 78, 0, 26], ⟨129, true, (111169/1000000)⟩⟩, ⟨.polynomial 20, [74, 65, 40, 67, 26], ⟨139, true, (66281/500000)⟩⟩, ⟨.polynomial 22, [10, 87, 37, 93, 83, 88, 51], ⟨46, true, (121673/1000000)⟩⟩, ⟨.polynomial 67, [84, 13, 71, 92, 6, 87, 58], ⟨127, true, (239571/1000000)⟩⟩, ⟨.polynomial 68, [77, 87, 43, 16, 34, 88, 61], ⟨156, true, (160667/1000000)⟩⟩, ⟨.polynomial 24, [91, 4, 88, 85, 17, 83, 66], ⟨569, true, (173673/1000000)⟩⟩, ⟨.polynomial 25, [30, 5, 16, 84, 89, 2, 67], ⟨679, true, (29657/200000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (29657/200000)⟩, ⟨569, true, (173673/1000000)⟩, ⟨156, true, (160667/1000000)⟩, ⟨127, true, (239571/1000000)⟩, ⟨46, true, (121673/1000000)⟩, ⟨139, true, (66281/500000)⟩, ⟨129, true, (111169/1000000)⟩, ⟨149, true, (96847/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [24, 29, 19, 47, 22, 86, 66], ⟨279, true, (1511/10000)⟩⟩, ⟨.polynomial 27, [22, 80, 76, 95, 19, 85, 55], ⟨47, true, (70357/500000)⟩⟩, ⟨.polynomial 29, [46, 77, 81, 90, 88, 85, 53], ⟨237, true, (54683/250000)⟩⟩, ⟨.polynomial 70, [103, 51, 26, 89, 102, 82, 61], ⟨57, true, (102959/1000000)⟩⟩, ⟨.polynomial 32, [104, 6, 48, 96, 98, 89, 56], ⟨25, true, (17863/62500)⟩⟩, ⟨.polynomial 32, [105, 7, 49, 97, 99, 90, 74], ⟨136, true, (18147/125000)⟩⟩, ⟨.polynomial 71, [49, 98, 26, 91, 103, 8, 75], ⟨168, true, (116111/1000000)⟩⟩, ⟨.polynomial 72, [48, 106, 72], ⟨123, false, (62999/100000)⟩⟩]
def state12 : List Endpoint := [⟨123, false, (62999/100000)⟩, ⟨168, true, (116111/1000000)⟩, ⟨136, true, (18147/125000)⟩, ⟨25, true, (17863/62500)⟩, ⟨57, true, (102959/1000000)⟩, ⟨237, true, (54683/250000)⟩, ⟨47, true, (70357/500000)⟩, ⟨279, true, (1511/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [21, 100, 2], ⟨13, true, (183519/500000)⟩⟩, ⟨.polynomial 33, [22, 99, 45], ⟨39, true, (9783/25000)⟩⟩, ⟨.polynomial 34, [8, 6, 88], ⟨45, true, (336673/1000000)⟩⟩, ⟨.polynomial 35, [15, 103, 19], ⟨14, true, (100687/250000)⟩⟩, ⟨.polynomial 37, [105, 102, 13], ⟨59, true, (359673/1000000)⟩⟩, ⟨.polynomial 38, [9, 41, 85], ⟨58, true, (368927/1000000)⟩⟩, ⟨.polynomial 39, [106, 26, 7], ⟨18, true, (19201/62500)⟩⟩, ⟨.polynomial 40, [46, 105, 15], ⟨79, true, (337911/1000000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (337911/1000000)⟩, ⟨18, true, (19201/62500)⟩, ⟨58, true, (368927/1000000)⟩, ⟨59, true, (359673/1000000)⟩, ⟨14, true, (100687/250000)⟩, ⟨45, true, (336673/1000000)⟩, ⟨39, true, (9783/25000)⟩, ⟨13, true, (183519/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨79, true, (337911/1000000)⟩, ⟨18, true, (19201/62500)⟩, ⟨58, true, (368927/1000000)⟩, ⟨59, true, (359673/1000000)⟩, ⟨14, true, (100687/250000)⟩, ⟨45, true, (336673/1000000)⟩, ⟨39, true, (9783/25000)⟩, ⟨13, true, (183519/500000)⟩, ⟨123, false, (62999/100000)⟩, ⟨168, true, (116111/1000000)⟩, ⟨136, true, (18147/125000)⟩, ⟨25, true, (17863/62500)⟩, ⟨57, true, (102959/1000000)⟩, ⟨237, true, (54683/250000)⟩, ⟨47, true, (70357/500000)⟩, ⟨279, true, (1511/10000)⟩, ⟨569, true, (173673/1000000)⟩, ⟨156, true, (160667/1000000)⟩, ⟨46, true, (121673/1000000)⟩, ⟨139, true, (66281/500000)⟩, ⟨148, true, (1457/10000)⟩, ⟨247, true, (133803/1000000)⟩, ⟨48, true, (118429/1000000)⟩, ⟨68, true, (19621/200000)⟩, ⟨24, true, (174861/1000000)⟩, ⟨289, true, (210677/1000000)⟩, ⟨239, true, (57329/250000)⟩, ⟨179, true, (19563/200000)⟩, ⟨456, false, (53063/100000)⟩, ⟨689, true, (36581/250000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨145, true, (295031/1000000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 25, 26, 27, 28, 30, 41, 42, 46, 50, 51, 54, 55, 56, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [23, 75, 29], ⟨89, true, (337429/1000000)⟩⟩, ⟨.polynomial 42, [14, 72, 65], ⟨235, true, (101183/250000)⟩⟩, ⟨.polynomial 43, [23, 73, 65], ⟨245, true, (319803/1000000)⟩⟩, ⟨.polynomial 74, [34], ⟨49, true, (99/200)⟩⟩, ⟨.polynomial 75, [35], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 76, [18, 37], ⟨278, true, (41373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [59, 76, 83, 88, 85, 4, 71], ⟨356, true, (9167/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [60, 77, 84, 89, 13, 33, 26], ⟨369, true, (208847/1000000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (208847/1000000)⟩, ⟨356, true, (9167/20000)⟩, ⟨278, true, (41373/250000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨245, true, (319803/1000000)⟩, ⟨235, true, (101183/250000)⟩, ⟨89, true, (337429/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [61, 78, 85, 90, 12, 81], ⟨146, true, (7613/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [62, 79, 86, 91, 23, 30, 69], ⟨467, true, (111993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [63, 80, 87, 92, 22, 81, 44], ⟨567, true, (6161/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [64, 81, 88, 93, 11, 26, 38], ⟨679, true, (2512/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [65, 82, 89, 94, 11, 37, 67], ⟨689, true, (1707/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 30, 90, 91, 37, 10, 86], ⟨246, true, (238877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [59, 30, 89, 92, 93, 20], ⟨36, true, (64889/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [60, 31, 90, 93, 17, 14], ⟨68, true, (99533/1000000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (99533/1000000)⟩, ⟨36, true, (64889/500000)⟩, ⟨246, true, (238877/1000000)⟩, ⟨689, true, (1707/10000)⟩, ⟨679, true, (2512/15625)⟩, ⟨567, true, (6161/62500)⟩, ⟨467, true, (111993/1000000)⟩, ⟨146, true, (7613/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [61, 32, 91, 94, 64, 49, 11], ⟨146, false, (29439/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [61, 81, 88, 30, 99, 2, 95], ⟨67, true, (48771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [61, 81, 89, 39, 88, 9, 35], ⟨167, true, (119239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 53, 79, 82, 43, 30, 102], ⟨27, true, (210697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 54, 80, 83, 100, 99, 27], ⟨37, true, (338027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 55, 81, 84, 43, 23, 22], ⟨78, true, (191619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [59, 56, 82, 85, 19, 95], ⟨247, true, (133961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [51, 12, 13, 86, 18, 81, 79], ⟨179, true, (112877/1000000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (112877/1000000)⟩, ⟨247, true, (133961/1000000)⟩, ⟨78, true, (191619/1000000)⟩, ⟨37, true, (338027/1000000)⟩, ⟨27, true, (210697/1000000)⟩, ⟨167, true, (119239/1000000)⟩, ⟨67, true, (48771/500000)⟩, ⟨146, false, (29439/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [22, 63], ⟨239, true, (119981/500000)⟩⟩, ⟨.polynomial 53, [28, 74], ⟨359, true, (36263/250000)⟩⟩, ⟨.polynomial 77, [5, 38, 90], ⟨35, true, (266993/500000)⟩⟩, ⟨.polynomial 54, [12, 104, 37], ⟨13, true, (183977/500000)⟩⟩, ⟨.polynomial 55, [13, 103, 20], ⟨39, true, (3453/8000)⟩⟩, ⟨.polynomial 56, [47, 106, 20], ⟨14, true, (202499/500000)⟩⟩, ⟨.polynomial 57, [42, 8, 87], ⟨58, true, (193789/500000)⟩⟩, ⟨.polynomial 59, [108, 13, 12], ⟨17, true, (309781/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (309781/1000000)⟩, ⟨58, true, (193789/500000)⟩, ⟨14, true, (202499/500000)⟩, ⟨39, true, (3453/8000)⟩, ⟨13, true, (183977/500000)⟩, ⟨35, true, (266993/500000)⟩, ⟨359, true, (36263/250000)⟩, ⟨239, true, (119981/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 78, [109, 16, 41], ⟨18, true, (77161/250000)⟩⟩, ⟨.polynomial 60, [15, 108, 21], ⟨79, true, (35131/100000)⟩⟩, ⟨.polynomial 61, [18, 109, 21], ⟨89, true, (363233/1000000)⟩⟩, ⟨.polynomial 62, [12, 106, 98], ⟨245, true, (319961/1000000)⟩⟩, ⟨.polynomial 79, [107, 30, 93], ⟨258, true, (87873/250000)⟩⟩, ⟨.polynomial 63, [121, 7, 120, 117, 87], ⟨24, true, (11041/62500)⟩⟩, ⟨.polynomial 64, [11, 113, 9, 116, 83], ⟨36, true, (27213/200000)⟩⟩, ⟨.polynomial 65, [117, 4, 8, 114, 84], ⟨68, true, (105797/1000000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (105797/1000000)⟩, ⟨36, true, (27213/200000)⟩, ⟨24, true, (11041/62500)⟩, ⟨258, true, (87873/250000)⟩, ⟨245, true, (319961/1000000)⟩, ⟨89, true, (363233/1000000)⟩, ⟨79, true, (35131/100000)⟩, ⟨18, true, (77161/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨68, true, (105797/1000000)⟩, ⟨36, true, (27213/200000)⟩, ⟨24, true, (11041/62500)⟩, ⟨258, true, (87873/250000)⟩, ⟨245, true, (319961/1000000)⟩, ⟨79, true, (35131/100000)⟩, ⟨18, true, (77161/250000)⟩, ⟨17, true, (309781/1000000)⟩, ⟨58, true, (193789/500000)⟩, ⟨14, true, (202499/500000)⟩, ⟨39, true, (3453/8000)⟩, ⟨13, true, (183977/500000)⟩, ⟨35, true, (266993/500000)⟩, ⟨359, true, (36263/250000)⟩, ⟨239, true, (119981/500000)⟩, ⟨179, true, (112877/1000000)⟩, ⟨78, true, (191619/1000000)⟩, ⟨37, true, (338027/1000000)⟩, ⟨27, true, (210697/1000000)⟩, ⟨146, false, (29439/62500)⟩, ⟨246, true, (238877/1000000)⟩, ⟨689, true, (1707/10000)⟩, ⟨369, true, (208847/1000000)⟩, ⟨356, true, (9167/20000)⟩, ⟨149, true, (1/5)⟩, ⟨49, true, (99/200)⟩, ⟨235, true, (101183/250000)⟩, ⟨59, true, (359673/1000000)⟩, ⟨45, true, (336673/1000000)⟩, ⟨123, false, (62999/100000)⟩, ⟨136, true, (18147/125000)⟩, ⟨25, true, (17863/62500)⟩, ⟨237, true, (54683/250000)⟩, ⟨148, true, (1457/10000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨145, true, (295031/1000000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 26, 27, 32, 33, 35, 36, 38, 43, 45, 48, 50, 51, 53, 60, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [82, 65, 28, 70, 46], ⟨48, true, (30627/250000)⟩⟩, ⟨.polynomial 8, [5, 64, 77, 67, 43], ⟨247, true, (133987/1000000)⟩⟩, ⟨.polynomial 80, [13, 26, 81, 73, 54], ⟨139, true, (1523/10000)⟩⟩, ⟨.polynomial 81, [9, 27, 82, 36, 55], ⟨189, true, (99973/1000000)⟩⟩, ⟨.polynomial 19, [80, 63, 77, 28, 23], ⟨129, true, (67547/500000)⟩⟩, ⟨.polynomial 22, [9, 85, 43, 89, 81, 86, 52], ⟨46, true, (24359/200000)⟩⟩, ⟨.polynomial 82, [82, 84, 79, 31, 26, 85, 62], ⟨146, true, (39363/200000)⟩⟩, ⟨.polynomial 68, [75, 85, 37, 34, 30, 86, 60], ⟨156, true, (85843/500000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (85843/500000)⟩, ⟨146, true, (39363/200000)⟩, ⟨46, true, (24359/200000)⟩, ⟨129, true, (67547/500000)⟩, ⟨189, true, (99973/1000000)⟩, ⟨139, true, (1523/10000)⟩, ⟨247, true, (133987/1000000)⟩, ⟨48, true, (30627/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [89, 3, 86, 83, 35, 81, 65], ⟨569, true, (181939/1000000)⟩⟩, ⟨.polynomial 83, [33, 93, 88, 29, 34, 82, 61], ⟨269, true, (115341/1000000)⟩⟩, ⟨.polynomial 69, [23, 28, 37, 42, 20, 84, 65], ⟨279, true, (170423/1000000)⟩⟩, ⟨.polynomial 84, [24, 94, 38, 88, 21, 14, 66], ⟨289, true, (56661/250000)⟩⟩, ⟨.polynomial 27, [21, 79, 75, 24, 19, 84, 57], ⟨47, true, (143281/1000000)⟩⟩, ⟨.polynomial 29, [39, 76, 80, 89, 87, 84, 55], ⟨237, true, (55431/250000)⟩⟩, ⟨.polynomial 85, [100, 78, 40, 39, 45, 83, 69], ⟨249, true, (309591/1000000)⟩⟩, ⟨.polynomial 70, [101, 54, 26, 89, 100, 82, 44], ⟨57, true, (111599/1000000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (111599/1000000)⟩, ⟨249, true, (309591/1000000)⟩, ⟨237, true, (55431/250000)⟩, ⟨47, true, (143281/1000000)⟩, ⟨289, true, (56661/250000)⟩, ⟨279, true, (170423/1000000)⟩, ⟨269, true, (115341/1000000)⟩, ⟨569, true, (181939/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [102, 8, 42, 96, 28, 89, 59], ⟨25, true, (294641/1000000)⟩⟩, ⟨.polynomial 32, [103, 9, 43, 97, 29, 90, 75], ⟨136, true, (149663/1000000)⟩⟩, ⟨.polynomial 71, [21, 98, 26, 91, 101, 10, 76], ⟨168, true, (61377/500000)⟩⟩, ⟨.polynomial 86, [103, 97, 9], ⟨29, true, (301341/1000000)⟩⟩, ⟨.polynomial 87, [37, 4, 87], ⟨35, true, (271313/500000)⟩⟩, ⟨.polynomial 73, [22, 101, 3], ⟨13, true, (47341/125000)⟩⟩, ⟨.polynomial 33, [23, 100, 44], ⟨39, true, (54739/125000)⟩⟩, ⟨.polynomial 34, [10, 7, 89], ⟨45, true, (8697/25000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (8697/25000)⟩, ⟨39, true, (54739/125000)⟩, ⟨13, true, (47341/125000)⟩, ⟨35, true, (271313/500000)⟩, ⟨29, true, (301341/1000000)⟩, ⟨168, true, (61377/500000)⟩, ⟨136, true, (149663/1000000)⟩, ⟨25, true, (294641/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [18, 104, 17], ⟨14, true, (41161/100000)⟩⟩, ⟨.polynomial 36, [106, 105, 17], ⟨15, true, (178843/500000)⟩⟩, ⟨.polynomial 37, [107, 104, 17], ⟨59, true, (367939/1000000)⟩⟩, ⟨.polynomial 38, [11, 43, 87], ⟨58, true, (198109/500000)⟩⟩, ⟨.polynomial 39, [108, 28, 9], ⟨18, true, (321551/1000000)⟩⟩, ⟨.polynomial 41, [29, 107, 50], ⟨89, true, (369497/1000000)⟩⟩, ⟨.polynomial 42, [16, 104, 97], ⟨235, true, (101931/250000)⟩⟩, ⟨.polynomial 43, [29, 105, 97], ⟨245, true, (319987/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (319987/1000000)⟩, ⟨235, true, (101931/250000)⟩, ⟨89, true, (369497/1000000)⟩, ⟨18, true, (321551/1000000)⟩, ⟨58, true, (198109/500000)⟩, ⟨59, true, (367939/1000000)⟩, ⟨15, true, (178843/500000)⟩, ⟨14, true, (41161/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 88, [50, 73], ⟨267, true, (159741/1000000)⟩⟩, ⟨.polynomial 76, [19, 70], ⟨278, true, (33551/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [91, 107, 114, 118, 13, 3, 102], ⟨356, true, (231419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [92, 108, 115, 119, 12, 49, 32], ⟨369, true, (58099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [93, 109, 116, 120, 23, 34, 99], ⟨467, true, (14073/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [94, 110, 117, 121, 62, 22, 61], ⟨469, true, (8963/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [95, 111, 118, 122, 22, 112, 77], ⟨567, true, (10043/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [96, 112, 119, 123, 44, 28, 54], ⟨679, true, (176387/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (176387/1000000)⟩, ⟨567, true, (10043/100000)⟩, ⟨469, true, (8963/31250)⟩, ⟨467, true, (14073/125000)⟩, ⟨369, true, (58099/250000)⟩, ⟨356, true, (231419/500000)⟩, ⟨278, true, (33551/200000)⟩, ⟨267, true, (159741/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨679, true, (176387/1000000)⟩, ⟨567, true, (10043/100000)⟩, ⟨469, true, (8963/31250)⟩, ⟨467, true, (14073/125000)⟩, ⟨369, true, (58099/250000)⟩, ⟨356, true, (231419/500000)⟩, ⟨278, true, (33551/200000)⟩, ⟨267, true, (159741/1000000)⟩, ⟨245, true, (319987/1000000)⟩, ⟨235, true, (101931/250000)⟩, ⟨89, true, (369497/1000000)⟩, ⟨18, true, (321551/1000000)⟩, ⟨58, true, (198109/500000)⟩, ⟨59, true, (367939/1000000)⟩, ⟨15, true, (178843/500000)⟩, ⟨14, true, (41161/100000)⟩, ⟨45, true, (8697/25000)⟩, ⟨39, true, (54739/125000)⟩, ⟨13, true, (47341/125000)⟩, ⟨35, true, (271313/500000)⟩, ⟨29, true, (301341/1000000)⟩, ⟨168, true, (61377/500000)⟩, ⟨136, true, (149663/1000000)⟩, ⟨25, true, (294641/1000000)⟩, ⟨57, true, (111599/1000000)⟩, ⟨237, true, (55431/250000)⟩, ⟨289, true, (56661/250000)⟩, ⟨569, true, (181939/1000000)⟩, ⟨156, true, (85843/500000)⟩, ⟨46, true, (24359/200000)⟩, ⟨129, true, (67547/500000)⟩, ⟨189, true, (99973/1000000)⟩, ⟨48, true, (30627/250000)⟩, ⟨24, true, (11041/62500)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨148, true, (1457/10000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨145, true, (295031/1000000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 32, 34, 35, 36, 39, 42, 64, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [60, 76, 82, 86, 10, 26, 31], ⟨689, true, (46247/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [54, 29, 83, 84, 34, 9, 79], ⟨246, true, (3753/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [54, 29, 82, 85, 21, 19], ⟨36, true, (17271/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [55, 30, 83, 86, 15, 13], ⟨68, true, (107897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [55, 74, 81, 29, 90, 1, 87], ⟨67, true, (49289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,6, false⟩, [56, 75, 82, 30, 81, 27, 33], ⟨167, true, (3849/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 48, 72, 75, 39, 29, 93], ⟨27, true, (42673/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 49, 73, 76, 91, 26, 25], ⟨37, true, (342133/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (342133/1000000)⟩, ⟨27, true, (42673/200000)⟩, ⟨167, true, (3849/31250)⟩, ⟨67, true, (49289/500000)⟩, ⟨68, true, (107897/1000000)⟩, ⟨36, true, (17271/125000)⟩, ⟨246, true, (3753/15625)⟩, ⟨689, true, (46247/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 50, 74, 77, 40, 20, 19], ⟨78, true, (100637/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [54, 51, 75, 78, 17, 87], ⟨247, true, (133991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [47, 11, 13, 79, 44, 74, 72], ⟨179, true, (113251/1000000)⟩⟩, ⟨.polynomial 51, [20, 58], ⟨239, true, (30217/125000)⟩⟩, ⟨.polynomial 53, [25, 68], ⟨359, true, (74193/500000)⟩⟩, ⟨.polynomial 77, [5, 37, 83], ⟨35, true, (136683/250000)⟩⟩, ⟨.polynomial 54, [11, 96, 36], ⟨13, true, (380831/1000000)⟩⟩, ⟨.polynomial 55, [12, 95, 19], ⟨39, true, (115891/250000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (115891/250000)⟩, ⟨13, true, (380831/1000000)⟩, ⟨35, true, (136683/250000)⟩, ⟨359, true, (74193/500000)⟩, ⟨239, true, (30217/125000)⟩, ⟨179, true, (113251/1000000)⟩, ⟨247, true, (133991/1000000)⟩, ⟨78, true, (100637/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 89, [45, 96, 18], ⟨49, true, (501611/1000000)⟩⟩, ⟨.polynomial 57, [41, 8, 80], ⟨58, true, (405873/1000000)⟩⟩, ⟨.polynomial 59, [100, 13, 12], ⟨17, true, (157373/500000)⟩⟩, ⟨.polynomial 78, [101, 15, 40], ⟨18, true, (323651/1000000)⟩⟩, ⟨.polynomial 60, [15, 100, 20], ⟨79, true, (73593/200000)⟩⟩, ⟨.polynomial 61, [17, 101, 20], ⟨89, true, (77177/200000)⟩⟩, ⟨.polynomial 62, [12, 99, 91], ⟨245, true, (319991/1000000)⟩⟩, ⟨.polynomial 79, [100, 29, 86], ⟨258, true, (70751/200000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (70751/200000)⟩, ⟨245, true, (319991/1000000)⟩, ⟨89, true, (77177/200000)⟩, ⟨79, true, (73593/200000)⟩, ⟨18, true, (323651/1000000)⟩, ⟨17, true, (157373/500000)⟩, ⟨58, true, (405873/1000000)⟩, ⟨49, true, (501611/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [112, 39, 111, 108, 81], ⟨24, true, (177587/1000000)⟩⟩, ⟨.polynomial 64, [11, 105, 9, 108, 77], ⟨36, true, (71181/500000)⟩⟩, ⟨.polynomial 65, [109, 4, 8, 106, 78], ⟨68, true, (111567/1000000)⟩⟩, ⟨.polynomial 7, [111, 95, 43, 100, 76], ⟨48, true, (31181/250000)⟩⟩, ⟨.polynomial 8, [5, 94, 106, 97, 73], ⟨247, true, (16749/125000)⟩⟩, ⟨.polynomial 80, [14, 63, 110, 103, 84], ⟨139, true, (3893/25000)⟩⟩, ⟨.polynomial 81, [10, 64, 111, 66, 85], ⟨189, true, (103959/1000000)⟩⟩, ⟨.polynomial 22, [8, 113, 72, 117, 109, 114, 81], ⟨46, true, (121799/1000000)⟩⟩]
def state27 : List Endpoint := [⟨46, true, (121799/1000000)⟩, ⟨189, true, (103959/1000000)⟩, ⟨139, true, (3893/25000)⟩, ⟨247, true, (16749/125000)⟩, ⟨48, true, (31181/250000)⟩, ⟨68, true, (111567/1000000)⟩, ⟨36, true, (71181/500000)⟩, ⟨24, true, (177587/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 90, [9, 113, 73, 52, 110, 45, 86], ⟨125, true, (353649/1000000)⟩⟩, ⟨.polynomial 82, [111, 113, 109, 16, 31, 114, 92], ⟨146, true, (39619/200000)⟩⟩, ⟨.polynomial 67, [112, 13, 100, 54, 5, 115, 88], ⟨127, true, (6513/25000)⟩⟩, ⟨.polynomial 91, [111, 14, 42, 116, 0, 115, 94], ⟨167, true, (63679/500000)⟩⟩, ⟨.polynomial 68, [107, 116, 58, 49, 41, 117, 92], ⟨156, true, (8779/50000)⟩⟩, ⟨.polynomial 24, [120, 67, 117, 4, 50, 113, 97], ⟨569, true, (91913/500000)⟩⟩, ⟨.polynomial 83, [72, 124, 119, 36, 21, 114, 93], ⟨269, true, (727/6250)⟩⟩, ⟨.polynomial 69, [26, 32, 52, 64, 23, 116, 97], ⟨279, true, (11149/62500)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (11149/62500)⟩, ⟨269, true, (727/6250)⟩, ⟨569, true, (91913/500000)⟩, ⟨156, true, (8779/50000)⟩, ⟨167, true, (63679/500000)⟩, ⟨127, true, (6513/25000)⟩, ⟨146, true, (39619/200000)⟩, ⟨125, true, (353649/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨279, true, (11149/62500)⟩, ⟨269, true, (727/6250)⟩, ⟨569, true, (91913/500000)⟩, ⟨156, true, (8779/50000)⟩, ⟨167, true, (63679/500000)⟩, ⟨146, true, (39619/200000)⟩, ⟨125, true, (353649/1000000)⟩, ⟨46, true, (121799/1000000)⟩, ⟨189, true, (103959/1000000)⟩, ⟨139, true, (3893/25000)⟩, ⟨247, true, (16749/125000)⟩, ⟨48, true, (31181/250000)⟩, ⟨68, true, (111567/1000000)⟩, ⟨36, true, (71181/500000)⟩, ⟨24, true, (177587/1000000)⟩, ⟨258, true, (70751/200000)⟩, ⟨79, true, (73593/200000)⟩, ⟨17, true, (157373/500000)⟩, ⟨58, true, (405873/1000000)⟩, ⟨49, true, (501611/1000000)⟩, ⟨39, true, (115891/250000)⟩, ⟨13, true, (380831/1000000)⟩, ⟨35, true, (136683/250000)⟩, ⟨359, true, (74193/500000)⟩, ⟨239, true, (30217/125000)⟩, ⟨179, true, (113251/1000000)⟩, ⟨78, true, (100637/500000)⟩, ⟨37, true, (342133/1000000)⟩, ⟨27, true, (42673/200000)⟩, ⟨689, true, (46247/250000)⟩, ⟨469, true, (8963/31250)⟩, ⟨369, true, (58099/250000)⟩, ⟨235, true, (101931/250000)⟩, ⟨59, true, (367939/1000000)⟩, ⟨15, true, (178843/500000)⟩, ⟨14, true, (41161/100000)⟩, ⟨25, true, (294641/1000000)⟩, ⟨129, true, (67547/500000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨157, true, (109031/1000000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 39, 42, 44, 49, 53, 54, 55, 63, 70, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 92, [73, 87, 34, 81, 21, 15, 60], ⟨128, true, (15491/62500)⟩⟩, ⟨.polynomial 84, [24, 88, 34, 82, 21, 16, 61], ⟨289, true, (241879/1000000)⟩⟩, ⟨.polynomial 27, [37, 74, 70, 24, 19, 79, 52], ⟨47, true, (29207/200000)⟩⟩, ⟨.polynomial 29, [35, 71, 75, 83, 82, 79, 50], ⟨237, true, (222223/1000000)⟩⟩, ⟨.polynomial 85, [94, 73, 36, 23, 40, 78, 64], ⟨249, true, (63311/200000)⟩⟩, ⟨.polynomial 70, [95, 49, 26, 84, 94, 77, 44], ⟨57, true, (227/2000)⟩⟩, ⟨.polynomial 32, [96, 9, 38, 90, 28, 84, 54], ⟨25, true, (5997/20000)⟩⟩, ⟨.polynomial 32, [97, 10, 39, 91, 29, 85, 70], ⟨136, true, (152309/1000000)⟩⟩]
def state29 : List Endpoint := [⟨136, true, (152309/1000000)⟩, ⟨25, true, (5997/20000)⟩, ⟨57, true, (227/2000)⟩, ⟨249, true, (63311/200000)⟩, ⟨237, true, (222223/1000000)⟩, ⟨47, true, (29207/200000)⟩, ⟨289, true, (241879/1000000)⟩, ⟨128, true, (15491/62500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 71, [23, 92, 26, 86, 95, 11, 71], ⟨168, true, (126049/1000000)⟩⟩, ⟨.polynomial 86, [97, 91, 10], ⟨29, true, (3779/12500)⟩⟩, ⟨.polynomial 87, [37, 4, 82], ⟨35, true, (548633/1000000)⟩⟩, ⟨.polynomial 73, [24, 95, 3], ⟨13, true, (387671/1000000)⟩⟩, ⟨.polynomial 33, [25, 94, 43], ⟨39, true, (233879/500000)⟩⟩, ⟨.polynomial 34, [10, 7, 84], ⟨45, true, (70507/200000)⟩⟩, ⟨.polynomial 35, [21, 98, 19], ⟨14, true, (206447/500000)⟩⟩, ⟨.polynomial 93, [22, 97, 45], ⟨49, true, (100323/200000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (100323/200000)⟩, ⟨14, true, (206447/500000)⟩, ⟨45, true, (70507/200000)⟩, ⟨39, true, (233879/500000)⟩, ⟨13, true, (387671/1000000)⟩, ⟨35, true, (548633/1000000)⟩, ⟨29, true, (3779/12500)⟩, ⟨168, true, (126049/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [101, 100, 19], ⟨15, true, (18079/50000)⟩⟩, ⟨.polynomial 37, [102, 99, 19], ⟨59, true, (184913/500000)⟩⟩, ⟨.polynomial 38, [12, 44, 83], ⟨58, true, (203887/500000)⟩⟩, ⟨.polynomial 39, [103, 31, 10], ⟨18, true, (41327/125000)⟩⟩, ⟨.polynomial 41, [32, 102, 49], ⟨89, true, (77911/200000)⟩⟩, ⟨.polynomial 42, [17, 100, 93], ⟨235, true, (408223/1000000)⟩⟩, ⟨.polynomial 43, [32, 101, 93], ⟨245, true, (39999/125000)⟩⟩, ⟨.polynomial 88, [51, 69], ⟨267, true, (161763/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (161763/1000000)⟩, ⟨245, true, (39999/125000)⟩, ⟨235, true, (408223/1000000)⟩, ⟨89, true, (77911/200000)⟩, ⟨18, true, (41327/125000)⟩, ⟨58, true, (203887/500000)⟩, ⟨59, true, (184913/500000)⟩, ⟨15, true, (18079/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 76, [20, 67], ⟨278, true, (168133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [87, 103, 109, 113, 14, 3, 98], ⟨356, true, (116103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [88, 104, 110, 114, 13, 50, 35], ⟨369, true, (120567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [89, 105, 111, 115, 24, 37, 95], ⟨467, true, (14147/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [90, 106, 112, 116, 12, 23, 66], ⟨469, true, (28973/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [91, 107, 113, 117, 23, 108, 73], ⟨567, true, (50419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [92, 108, 114, 118, 46, 30, 55], ⟨679, true, (181883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [93, 109, 115, 119, 10, 29, 39], ⟨689, true, (48709/250000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (48709/250000)⟩, ⟨679, true, (181883/1000000)⟩, ⟨567, true, (50419/500000)⟩, ⟨469, true, (28973/100000)⟩, ⟨467, true, (14147/125000)⟩, ⟨369, true, (120567/500000)⟩, ⟨356, true, (116103/250000)⟩, ⟨278, true, (168133/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨689, true, (48709/250000)⟩, ⟨679, true, (181883/1000000)⟩, ⟨567, true, (50419/500000)⟩, ⟨469, true, (28973/100000)⟩, ⟨467, true, (14147/125000)⟩, ⟨369, true, (120567/500000)⟩, ⟨356, true, (116103/250000)⟩, ⟨278, true, (168133/1000000)⟩, ⟨267, true, (161763/1000000)⟩, ⟨245, true, (39999/125000)⟩, ⟨235, true, (408223/1000000)⟩, ⟨89, true, (77911/200000)⟩, ⟨18, true, (41327/125000)⟩, ⟨58, true, (203887/500000)⟩, ⟨59, true, (184913/500000)⟩, ⟨15, true, (18079/50000)⟩, ⟨14, true, (206447/500000)⟩, ⟨45, true, (70507/200000)⟩, ⟨39, true, (233879/500000)⟩, ⟨13, true, (387671/1000000)⟩, ⟨35, true, (548633/1000000)⟩, ⟨29, true, (3779/12500)⟩, ⟨168, true, (126049/1000000)⟩, ⟨136, true, (152309/1000000)⟩, ⟨25, true, (5997/20000)⟩, ⟨57, true, (227/2000)⟩, ⟨237, true, (222223/1000000)⟩, ⟨128, true, (15491/62500)⟩, ⟨569, true, (91913/500000)⟩, ⟨156, true, (8779/50000)⟩, ⟨167, true, (63679/500000)⟩, ⟨125, true, (353649/1000000)⟩, ⟨46, true, (121799/1000000)⟩, ⟨247, true, (16749/125000)⟩, ⟨48, true, (31181/250000)⟩, ⟨24, true, (177587/1000000)⟩, ⟨258, true, (70751/200000)⟩, ⟨129, true, (67547/500000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 34, 35, 36, 38, 39, 42, 43, 46, 47, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [54, 29, 83, 84, 35, 9, 79], ⟨246, true, (240861/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [55, 30, 84, 85, 87, 37, 28], ⟨268, true, (37891/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [55, 30, 83, 86, 22, 20], ⟨36, true, (143221/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [56, 31, 84, 87, 16, 14], ⟨68, true, (3511/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [56, 75, 82, 30, 91, 1, 88], ⟨67, true, (49601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [57, 76, 83, 31, 36, 77], ⟨157, true, (109097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [52, 0, 73, 76, 41, 30, 94], ⟨27, true, (107427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 1, 74, 77, 92, 27, 26], ⟨37, true, (21539/62500)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (21539/62500)⟩, ⟨27, true, (107427/500000)⟩, ⟨157, true, (109097/1000000)⟩, ⟨67, true, (49601/500000)⟩, ⟨68, true, (3511/31250)⟩, ⟨36, true, (143221/1000000)⟩, ⟨268, true, (37891/250000)⟩, ⟨246, true, (240861/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 2, 75, 78, 42, 21, 20], ⟨78, true, (51547/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [49, 11, 13, 79, 47, 74, 72], ⟨179, true, (113333/1000000)⟩⟩, ⟨.polynomial 51, [20, 58], ⟨239, true, (242031/1000000)⟩⟩, ⟨.polynomial 53, [25, 68], ⟨359, true, (149147/1000000)⟩⟩, ⟨.polynomial 77, [4, 37, 83], ⟨35, true, (137781/250000)⟩⟩, ⟨.polynomial 54, [10, 96, 36], ⟨13, true, (38853/100000)⟩⟩, ⟨.polynomial 55, [11, 95, 19], ⟨39, true, (95471/200000)⟩⟩, ⟨.polynomial 89, [47, 96, 18], ⟨49, true, (504529/1000000)⟩⟩]
def state34 : List Endpoint := [⟨49, true, (504529/1000000)⟩, ⟨39, true, (95471/200000)⟩, ⟨13, true, (38853/100000)⟩, ⟨35, true, (137781/250000)⟩, ⟨359, true, (149147/1000000)⟩, ⟨239, true, (242031/1000000)⟩, ⟨179, true, (113333/1000000)⟩, ⟨78, true, (51547/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [41, 7, 80], ⟨58, true, (25793/62500)⟩⟩, ⟨.polynomial 59, [100, 12, 47], ⟨17, true, (7989/25000)⟩⟩, ⟨.polynomial 78, [101, 14, 40], ⟨18, true, (331401/1000000)⟩⟩, ⟨.polynomial 60, [14, 100, 20], ⟨79, true, (74817/200000)⟩⟩, ⟨.polynomial 61, [16, 101, 20], ⟨89, true, (100047/250000)⟩⟩, ⟨.polynomial 79, [99, 28, 85], ⟨258, true, (354133/1000000)⟩⟩, ⟨.polynomial 94, [92, 89, 16], ⟨145, true, (295097/1000000)⟩⟩, ⟨.polynomial 63, [112, 39, 111, 108, 81], ⟨24, true, (22221/125000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (22221/125000)⟩, ⟨145, true, (295097/1000000)⟩, ⟨258, true, (354133/1000000)⟩, ⟨89, true, (100047/250000)⟩, ⟨79, true, (74817/200000)⟩, ⟨18, true, (331401/1000000)⟩, ⟨17, true, (7989/25000)⟩, ⟨58, true, (25793/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [11, 105, 9, 108, 77], ⟨36, true, (36231/250000)⟩⟩, ⟨.polynomial 65, [109, 4, 8, 106, 78], ⟨68, true, (114543/1000000)⟩⟩, ⟨.polynomial 7, [111, 95, 43, 100, 76], ⟨48, true, (25129/200000)⟩⟩, ⟨.polynomial 10, [102, 96, 101, 4, 77], ⟨148, true, (145713/1000000)⟩⟩, ⟨.polynomial 80, [14, 66, 110, 103, 84], ⟨139, true, (31553/200000)⟩⟩, ⟨.polynomial 81, [10, 67, 111, 1, 85], ⟨189, true, (106019/1000000)⟩⟩, ⟨.polynomial 22, [39, 113, 7, 117, 109, 114, 81], ⟨46, true, (60903/500000)⟩⟩, ⟨.polynomial 90, [40, 113, 8, 52, 110, 45, 86], ⟨125, true, (71021/200000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (71021/200000)⟩, ⟨46, true, (60903/500000)⟩, ⟨189, true, (106019/1000000)⟩, ⟨139, true, (31553/200000)⟩, ⟨148, true, (145713/1000000)⟩, ⟨48, true, (25129/200000)⟩, ⟨68, true, (114543/1000000)⟩, ⟨36, true, (36231/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 82, [111, 113, 109, 16, 31, 114, 92], ⟨146, true, (7947/40000)⟩⟩, ⟨.polynomial 67, [112, 13, 100, 54, 66, 115, 88], ⟨127, true, (264159/1000000)⟩⟩, ⟨.polynomial 91, [111, 14, 42, 116, 0, 115, 94], ⟨167, true, (129261/1000000)⟩⟩, ⟨.polynomial 95, [112, 14, 33, 117, 62, 116, 95], ⟨168, true, (129197/1000000)⟩⟩, ⟨.polynomial 68, [108, 117, 59, 50, 42, 118, 93], ⟨156, true, (177257/1000000)⟩⟩, ⟨.polynomial 24, [121, 74, 118, 5, 51, 114, 98], ⟨569, true, (184543/1000000)⟩⟩, ⟨.polynomial 83, [76, 125, 120, 37, 22, 115, 94], ⟨269, true, (116763/1000000)⟩⟩, ⟨.polynomial 69, [27, 32, 53, 65, 24, 117, 98], ⟨279, true, (90487/500000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (90487/500000)⟩, ⟨269, true, (116763/1000000)⟩, ⟨569, true, (184543/1000000)⟩, ⟨156, true, (177257/1000000)⟩, ⟨168, true, (129197/1000000)⟩, ⟨167, true, (129261/1000000)⟩, ⟨127, true, (264159/1000000)⟩, ⟨146, true, (7947/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨279, true, (90487/500000)⟩, ⟨269, true, (116763/1000000)⟩, ⟨569, true, (184543/1000000)⟩, ⟨156, true, (177257/1000000)⟩, ⟨168, true, (129197/1000000)⟩, ⟨167, true, (129261/1000000)⟩, ⟨146, true, (7947/40000)⟩, ⟨125, true, (71021/200000)⟩, ⟨46, true, (60903/500000)⟩, ⟨189, true, (106019/1000000)⟩, ⟨139, true, (31553/200000)⟩, ⟨48, true, (25129/200000)⟩, ⟨68, true, (114543/1000000)⟩, ⟨36, true, (36231/250000)⟩, ⟨24, true, (22221/125000)⟩, ⟨258, true, (354133/1000000)⟩, ⟨79, true, (74817/200000)⟩, ⟨17, true, (7989/25000)⟩, ⟨49, true, (504529/1000000)⟩, ⟨39, true, (95471/200000)⟩, ⟨13, true, (38853/100000)⟩, ⟨35, true, (137781/250000)⟩, ⟨359, true, (149147/1000000)⟩, ⟨239, true, (242031/1000000)⟩, ⟨179, true, (113333/1000000)⟩, ⟨78, true, (51547/250000)⟩, ⟨37, true, (21539/62500)⟩, ⟨27, true, (107427/500000)⟩, ⟨157, true, (109097/1000000)⟩, ⟨689, true, (48709/250000)⟩, ⟨469, true, (28973/100000)⟩, ⟨369, true, (120567/500000)⟩, ⟨245, true, (39999/125000)⟩, ⟨235, true, (408223/1000000)⟩, ⟨59, true, (184913/500000)⟩, ⟨15, true, (18079/50000)⟩, ⟨14, true, (206447/500000)⟩, ⟨25, true, (5997/20000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 40, 43, 45, 49, 50, 54, 55, 56, 64, 73, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [73, 87, 35, 81, 20, 15, 60], ⟨128, true, (31443/125000)⟩⟩, ⟨.polynomial 84, [23, 88, 35, 82, 20, 16, 61], ⟨289, true, (61983/250000)⟩⟩, ⟨.polynomial 27, [38, 74, 70, 23, 19, 79, 52], ⟨47, true, (29463/200000)⟩⟩, ⟨.polynomial 29, [36, 71, 75, 83, 82, 79, 50], ⟨237, true, (111153/500000)⟩⟩, ⟨.polynomial 85, [94, 73, 37, 22, 41, 78, 64], ⟨249, true, (319497/1000000)⟩⟩, ⟨.polynomial 70, [95, 33, 25, 84, 94, 77, 45], ⟨57, true, (57323/500000)⟩⟩, ⟨.polynomial 32, [96, 9, 39, 90, 27, 84, 54], ⟨25, true, (301593/1000000)⟩⟩, ⟨.polynomial 32, [97, 10, 40, 91, 28, 85, 70], ⟨136, true, (76597/500000)⟩⟩]
def state38 : List Endpoint := [⟨136, true, (76597/500000)⟩, ⟨25, true, (301593/1000000)⟩, ⟨57, true, (57323/500000)⟩, ⟨249, true, (319497/1000000)⟩, ⟨237, true, (111153/500000)⟩, ⟨47, true, (29463/200000)⟩, ⟨289, true, (61983/250000)⟩, ⟨128, true, (31443/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 86, [96, 90, 9], ⟨29, true, (302763/1000000)⟩⟩, ⟨.polynomial 87, [35, 3, 81], ⟨35, true, (55227/100000)⟩⟩, ⟨.polynomial 73, [23, 94, 2], ⟨13, true, (195559/500000)⟩⟩, ⟨.polynomial 33, [24, 93, 42], ⟨39, true, (239529/500000)⟩⟩, ⟨.polynomial 34, [9, 6, 83], ⟨45, true, (354961/1000000)⟩⟩, ⟨.polynomial 35, [21, 97, 19], ⟨14, true, (413481/1000000)⟩⟩, ⟨.polynomial 93, [22, 96, 44], ⟨49, true, (63067/125000)⟩⟩, ⟨.polynomial 36, [100, 99, 18], ⟨15, true, (363257/1000000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (363257/1000000)⟩, ⟨49, true, (63067/125000)⟩, ⟨14, true, (413481/1000000)⟩, ⟨45, true, (354961/1000000)⟩, ⟨39, true, (239529/500000)⟩, ⟨13, true, (195559/500000)⟩, ⟨35, true, (55227/100000)⟩, ⟨29, true, (302763/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [101, 98, 18], ⟨59, true, (370543/1000000)⟩⟩, ⟨.polynomial 38, [11, 42, 82], ⟨58, true, (206917/500000)⟩⟩, ⟨.polynomial 39, [102, 30, 22], ⟨18, true, (16837/50000)⟩⟩, ⟨.polynomial 41, [31, 101, 48], ⟨89, true, (402379/1000000)⟩⟩, ⟨.polynomial 42, [16, 99, 92], ⟨235, true, (204153/500000)⟩⟩, ⟨.polynomial 88, [48, 67], ⟨267, true, (40723/250000)⟩⟩, ⟨.polynomial 76, [18, 66], ⟨278, true, (42049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [85, 101, 107, 111, 13, 2, 96], ⟨356, true, (11631/25000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (11631/25000)⟩, ⟨278, true, (42049/250000)⟩, ⟨267, true, (40723/250000)⟩, ⟨235, true, (204153/500000)⟩, ⟨89, true, (402379/1000000)⟩, ⟨18, true, (16837/50000)⟩, ⟨58, true, (206917/500000)⟩, ⟨59, true, (370543/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [86, 102, 108, 112, 12, 47, 34], ⟨369, true, (244789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [87, 103, 109, 113, 22, 63, 93], ⟨467, true, (2269/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [88, 104, 110, 114, 11, 21, 65], ⟨469, true, (72747/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [89, 105, 111, 115, 21, 106, 55], ⟨567, true, (50549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [90, 106, 112, 116, 44, 28, 52], ⟨679, true, (183799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [91, 107, 113, 117, 9, 27, 38], ⟨689, true, (200063/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 33, 114, 115, 44, 62, 110], ⟨246, true, (240991/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [86, 34, 115, 116, 118, 46, 30], ⟨268, true, (152137/1000000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (152137/1000000)⟩, ⟨246, true, (240991/1000000)⟩, ⟨689, true, (200063/1000000)⟩, ⟨679, true, (183799/1000000)⟩, ⟨567, true, (50549/500000)⟩, ⟨469, true, (72747/250000)⟩, ⟨467, true, (2269/20000)⟩, ⟨369, true, (244789/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨268, true, (152137/1000000)⟩, ⟨246, true, (240991/1000000)⟩, ⟨689, true, (200063/1000000)⟩, ⟨679, true, (183799/1000000)⟩, ⟨567, true, (50549/500000)⟩, ⟨469, true, (72747/250000)⟩, ⟨467, true, (2269/20000)⟩, ⟨369, true, (244789/1000000)⟩, ⟨356, true, (11631/25000)⟩, ⟨278, true, (42049/250000)⟩, ⟨267, true, (40723/250000)⟩, ⟨235, true, (204153/500000)⟩, ⟨89, true, (402379/1000000)⟩, ⟨18, true, (16837/50000)⟩, ⟨58, true, (206917/500000)⟩, ⟨59, true, (370543/1000000)⟩, ⟨15, true, (363257/1000000)⟩, ⟨14, true, (413481/1000000)⟩, ⟨45, true, (354961/1000000)⟩, ⟨39, true, (239529/500000)⟩, ⟨13, true, (195559/500000)⟩, ⟨35, true, (55227/100000)⟩, ⟨29, true, (302763/1000000)⟩, ⟨136, true, (76597/500000)⟩, ⟨25, true, (301593/1000000)⟩, ⟨57, true, (57323/500000)⟩, ⟨237, true, (111153/500000)⟩, ⟨128, true, (31443/125000)⟩, ⟨569, true, (184543/1000000)⟩, ⟨168, true, (129197/1000000)⟩, ⟨167, true, (129261/1000000)⟩, ⟨125, true, (71021/200000)⟩, ⟨46, true, (60903/500000)⟩, ⟨48, true, (25129/200000)⟩, ⟨24, true, (22221/125000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 34, 36, 37, 39, 40, 43, 46, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [52, 28, 80, 83, 21, 19], ⟨36, true, (5813/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [53, 29, 81, 84, 15, 13], ⟨68, true, (115013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 72, 79, 28, 88, 1, 85], ⟨67, true, (49731/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [54, 73, 80, 29, 34, 74], ⟨157, true, (27319/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 0, 70, 73, 38, 28, 91], ⟨27, true, (43053/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 1, 71, 74, 89, 26, 25], ⟨37, true, (86451/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [51, 2, 72, 75, 39, 20, 19], ⟨78, true, (3263/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [46, 11, 13, 76, 44, 71, 69], ⟨179, true, (56693/500000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (56693/500000)⟩, ⟨78, true, (3263/15625)⟩, ⟨37, true, (86451/250000)⟩, ⟨27, true, (43053/200000)⟩, ⟨157, true, (27319/250000)⟩, ⟨67, true, (49731/500000)⟩, ⟨68, true, (115013/1000000)⟩, ⟨36, true, (5813/40000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [19, 55], ⟨239, true, (242081/1000000)⟩⟩, ⟨.polynomial 77, [3, 34, 79], ⟨35, true, (11069/20000)⟩⟩, ⟨.polynomial 54, [9, 92, 33], ⟨13, true, (391519/1000000)⟩⟩, ⟨.polynomial 55, [10, 91, 18], ⟨39, true, (241557/500000)⟩⟩, ⟨.polynomial 89, [44, 92, 17], ⟨49, true, (252897/500000)⟩⟩, ⟨.polynomial 57, [38, 6, 76], ⟨58, true, (208239/500000)⟩⟩, ⟨.polynomial 59, [96, 11, 44], ⟨17, true, (321723/1000000)⟩⟩, ⟨.polynomial 78, [97, 13, 44], ⟨18, true, (33721/100000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (33721/100000)⟩, ⟨17, true, (321723/1000000)⟩, ⟨58, true, (208239/500000)⟩, ⟨49, true, (252897/500000)⟩, ⟨39, true, (241557/500000)⟩, ⟨13, true, (391519/1000000)⟩, ⟨35, true, (11069/20000)⟩, ⟨239, true, (242081/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 60, [13, 96, 19], ⟨79, true, (376261/1000000)⟩⟩, ⟨.polynomial 61, [15, 97, 19], ⟨89, true, (102019/250000)⟩⟩, ⟨.polynomial 79, [95, 27, 81], ⟨258, true, (88549/250000)⟩⟩, ⟨.polynomial 94, [88, 85, 15], ⟨145, true, (73819/250000)⟩⟩, ⟨.polynomial 63, [108, 37, 107, 104, 77], ⟨24, true, (177851/1000000)⟩⟩, ⟨.polynomial 64, [11, 101, 9, 104, 73], ⟨36, true, (146063/1000000)⟩⟩, ⟨.polynomial 65, [105, 4, 8, 102, 74], ⟨68, true, (29047/250000)⟩⟩, ⟨.polynomial 7, [107, 91, 41, 96, 72], ⟨48, true, (31531/250000)⟩⟩]
def state44 : List Endpoint := [⟨48, true, (31531/250000)⟩, ⟨68, true, (29047/250000)⟩, ⟨36, true, (146063/1000000)⟩, ⟨24, true, (177851/1000000)⟩, ⟨145, true, (73819/250000)⟩, ⟨258, true, (88549/250000)⟩, ⟨89, true, (102019/250000)⟩, ⟨79, true, (376261/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 10, [98, 92, 97, 4, 73], ⟨148, true, (145749/1000000)⟩⟩, ⟨.polynomial 80, [14, 62, 106, 99, 80], ⟨139, true, (158559/1000000)⟩⟩, ⟨.polynomial 81, [10, 63, 107, 1, 81], ⟨189, true, (53783/500000)⟩⟩, ⟨.polynomial 96, [110, 34, 107, 35, 67], ⟨569, true, (11567/62500)⟩⟩, ⟨.polynomial 97, [16, 95, 43, 100, 82], ⟨359, true, (149861/1000000)⟩⟩, ⟨.polynomial 22, [64, 111, 9, 115, 107, 112, 79], ⟨46, true, (60913/500000)⟩⟩, ⟨.polynomial 90, [65, 111, 10, 52, 108, 45, 84], ⟨125, true, (355739/1000000)⟩⟩, ⟨.polynomial 82, [109, 111, 107, 18, 32, 112, 90], ⟨146, true, (1989/10000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (1989/10000)⟩, ⟨125, true, (355739/1000000)⟩, ⟨46, true, (60913/500000)⟩, ⟨359, true, (149861/1000000)⟩, ⟨569, true, (11567/62500)⟩, ⟨189, true, (53783/500000)⟩, ⟨139, true, (158559/1000000)⟩, ⟨148, true, (145749/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 67, [110, 15, 98, 54, 68, 113, 86], ⟨127, true, (33183/125000)⟩⟩, ⟨.polynomial 91, [109, 16, 43, 114, 0, 113, 92], ⟨167, true, (65003/500000)⟩⟩, ⟨.polynomial 95, [110, 16, 34, 115, 61, 114, 93], ⟨168, true, (3279/25000)⟩⟩, ⟨.polynomial 68, [106, 115, 58, 50, 43, 116, 91], ⟨156, true, (17787/100000)⟩⟩, ⟨.polynomial 83, [73, 122, 117, 37, 23, 112, 91], ⟨269, true, (23387/200000)⟩⟩, ⟨.polynomial 69, [8, 32, 52, 63, 25, 114, 95], ⟨279, true, (182047/1000000)⟩⟩, ⟨.polynomial 92, [109, 123, 54, 117, 27, 19, 96], ⟨128, true, (126479/500000)⟩⟩, ⟨.polynomial 84, [10, 124, 54, 118, 27, 20, 97], ⟨289, true, (125223/500000)⟩⟩]
def state46 : List Endpoint := [⟨289, true, (125223/500000)⟩, ⟨128, true, (126479/500000)⟩, ⟨279, true, (182047/1000000)⟩, ⟨269, true, (23387/200000)⟩, ⟨156, true, (17787/100000)⟩, ⟨168, true, (3279/25000)⟩, ⟨167, true, (65003/500000)⟩, ⟨127, true, (33183/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨289, true, (125223/500000)⟩, ⟨128, true, (126479/500000)⟩, ⟨279, true, (182047/1000000)⟩, ⟨269, true, (23387/200000)⟩, ⟨156, true, (17787/100000)⟩, ⟨168, true, (3279/25000)⟩, ⟨167, true, (65003/500000)⟩, ⟨146, true, (1989/10000)⟩, ⟨125, true, (355739/1000000)⟩, ⟨46, true, (60913/500000)⟩, ⟨569, true, (11567/62500)⟩, ⟨189, true, (53783/500000)⟩, ⟨139, true, (158559/1000000)⟩, ⟨48, true, (31531/250000)⟩, ⟨68, true, (29047/250000)⟩, ⟨36, true, (146063/1000000)⟩, ⟨24, true, (177851/1000000)⟩, ⟨258, true, (88549/250000)⟩, ⟨79, true, (376261/1000000)⟩, ⟨17, true, (321723/1000000)⟩, ⟨49, true, (252897/500000)⟩, ⟨13, true, (391519/1000000)⟩, ⟨35, true, (11069/20000)⟩, ⟨239, true, (242081/1000000)⟩, ⟨179, true, (56693/500000)⟩, ⟨78, true, (3263/15625)⟩, ⟨37, true, (86451/250000)⟩, ⟨27, true, (43053/200000)⟩, ⟨157, true, (27319/250000)⟩, ⟨689, true, (200063/1000000)⟩, ⟨469, true, (72747/250000)⟩, ⟨369, true, (244789/1000000)⟩, ⟨235, true, (204153/500000)⟩, ⟨14, true, (413481/1000000)⟩, ⟨25, true, (301593/1000000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 42, 45, 47, 51, 57, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [33, 70, 66, 22, 19, 75, 48], ⟨47, true, (147929/1000000)⟩⟩, ⟨.polynomial 29, [33, 67, 71, 79, 78, 75, 46], ⟨237, true, (2779/12500)⟩⟩, ⟨.polynomial 85, [90, 69, 34, 22, 36, 74, 60], ⟨249, true, (40071/125000)⟩⟩, ⟨.polynomial 70, [91, 31, 24, 80, 90, 73, 41], ⟨57, true, (57557/500000)⟩⟩, ⟨.polynomial 32, [92, 8, 36, 86, 26, 80, 50], ⟨25, true, (60479/200000)⟩⟩, ⟨.polynomial 32, [93, 9, 37, 87, 27, 81, 66], ⟨136, true, (153601/1000000)⟩⟩, ⟨.polynomial 86, [92, 86, 9], ⟨29, true, (60587/200000)⟩⟩, ⟨.polynomial 87, [33, 3, 77], ⟨35, true, (276959/500000)⟩⟩]
def state47 : List Endpoint := [⟨35, true, (276959/500000)⟩, ⟨29, true, (60587/200000)⟩, ⟨136, true, (153601/1000000)⟩, ⟨25, true, (60479/200000)⟩, ⟨57, true, (57557/500000)⟩, ⟨249, true, (40071/125000)⟩, ⟨237, true, (2779/12500)⟩, ⟨47, true, (147929/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [23, 90, 2], ⟨13, true, (49083/125000)⟩⟩, ⟨.polynomial 33, [24, 89, 40], ⟨39, true, (120963/250000)⟩⟩, ⟨.polynomial 34, [9, 6, 79], ⟨45, true, (356043/1000000)⟩⟩, ⟨.polynomial 35, [20, 93, 18], ⟨14, true, (206863/500000)⟩⟩, ⟨.polynomial 93, [21, 92, 42], ⟨49, true, (252907/500000)⟩⟩, ⟨.polynomial 36, [96, 95, 17], ⟨15, true, (36387/100000)⟩⟩, ⟨.polynomial 37, [97, 94, 24], ⟨59, true, (5798/15625)⟩⟩, ⟨.polynomial 38, [11, 40, 78], ⟨58, true, (208473/500000)⟩⟩]
def state48 : List Endpoint := [⟨58, true, (208473/500000)⟩, ⟨59, true, (5798/15625)⟩, ⟨15, true, (36387/100000)⟩, ⟨49, true, (252907/500000)⟩, ⟨14, true, (206863/500000)⟩, ⟨45, true, (356043/1000000)⟩, ⟨39, true, (120963/250000)⟩, ⟨13, true, (49083/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 39, [98, 30, 21], ⟨18, true, (85087/250000)⟩⟩, ⟨.polynomial 41, [31, 97, 46], ⟨89, true, (409251/1000000)⟩⟩, ⟨.polynomial 42, [16, 95, 88], ⟨235, true, (1276/3125)⟩⟩, ⟨.polynomial 88, [46, 63], ⟨267, true, (40801/250000)⟩⟩, ⟨.polynomial 76, [18, 62], ⟨278, true, (84103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [81, 97, 103, 107, 13, 2, 92], ⟨356, true, (465601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [82, 98, 104, 108, 12, 45, 34], ⟨369, true, (123141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [83, 99, 105, 109, 22, 59, 89], ⟨467, true, (56791/500000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (56791/500000)⟩, ⟨369, true, (123141/500000)⟩, ⟨356, true, (465601/1000000)⟩, ⟨278, true, (84103/500000)⟩, ⟨267, true, (40801/250000)⟩, ⟨235, true, (1276/3125)⟩, ⟨89, true, (409251/1000000)⟩, ⟨18, true, (85087/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [84, 100, 106, 110, 11, 21, 61], ⟨469, true, (72873/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [85, 101, 107, 111, 21, 102, 53], ⟨567, true, (101237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [86, 102, 108, 112, 44, 28, 50], ⟨679, true, (92263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [87, 103, 109, 113, 9, 27, 38], ⟨689, true, (2537/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [81, 32, 110, 111, 44, 63, 106], ⟨246, true, (241051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [82, 33, 111, 112, 114, 46, 30], ⟨268, true, (30469/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [82, 40, 110, 113, 22, 20], ⟨36, true, (146233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [83, 41, 111, 114, 15, 13], ⟨68, true, (5821/50000)⟩⟩]
def state50 : List Endpoint := [⟨68, true, (5821/50000)⟩, ⟨36, true, (146233/1000000)⟩, ⟨268, true, (30469/200000)⟩, ⟨246, true, (241051/1000000)⟩, ⟨689, true, (2537/12500)⟩, ⟨679, true, (92263/500000)⟩, ⟨567, true, (101237/1000000)⟩, ⟨469, true, (72873/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨68, true, (5821/50000)⟩, ⟨36, true, (146233/1000000)⟩, ⟨268, true, (30469/200000)⟩, ⟨246, true, (241051/1000000)⟩, ⟨689, true, (2537/12500)⟩, ⟨679, true, (92263/500000)⟩, ⟨567, true, (101237/1000000)⟩, ⟨469, true, (72873/250000)⟩, ⟨467, true, (56791/500000)⟩, ⟨369, true, (123141/500000)⟩, ⟨356, true, (465601/1000000)⟩, ⟨278, true, (84103/500000)⟩, ⟨267, true, (40801/250000)⟩, ⟨235, true, (1276/3125)⟩, ⟨18, true, (85087/250000)⟩, ⟨58, true, (208473/500000)⟩, ⟨59, true, (5798/15625)⟩, ⟨15, true, (36387/100000)⟩, ⟨14, true, (206863/500000)⟩, ⟨45, true, (356043/1000000)⟩, ⟨13, true, (49083/125000)⟩, ⟨35, true, (276959/500000)⟩, ⟨29, true, (60587/200000)⟩, ⟨136, true, (153601/1000000)⟩, ⟨25, true, (60479/200000)⟩, ⟨57, true, (57557/500000)⟩, ⟨237, true, (2779/12500)⟩, ⟨128, true, (126479/500000)⟩, ⟨167, true, (65003/500000)⟩, ⟨125, true, (355739/1000000)⟩, ⟨46, true, (60913/500000)⟩, ⟨48, true, (31531/250000)⟩, ⟨24, true, (177851/1000000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 30, 33, 38, 40, 41, 45, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 68, 75, 26, 84, 1, 81], ⟨67, true, (49787/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [50, 69, 76, 27, 30, 70], ⟨157, true, (21871/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [45, 0, 66, 69, 34, 26, 87], ⟨27, true, (107727/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 1, 67, 70, 85, 24, 23], ⟨37, true, (10823/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 2, 68, 71, 35, 19, 18], ⟨78, true, (210271/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [42, 11, 13, 72, 40, 67, 65], ⟨179, true, (56707/500000)⟩⟩, ⟨.polynomial 51, [19, 51], ⟨239, true, (242089/1000000)⟩⟩, ⟨.polynomial 77, [3, 32, 75], ⟨35, true, (11089/20000)⟩⟩]
def state51 : List Endpoint := [⟨35, true, (11089/20000)⟩, ⟨239, true, (242089/1000000)⟩, ⟨179, true, (56707/500000)⟩, ⟨78, true, (210271/1000000)⟩, ⟨37, true, (10823/31250)⟩, ⟨27, true, (107727/500000)⟩, ⟨157, true, (21871/200000)⟩, ⟨67, true, (49787/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [9, 88, 31], ⟨13, true, (196417/500000)⟩⟩, ⟨.polynomial 55, [10, 87, 18], ⟨39, true, (97103/200000)⟩⟩, ⟨.polynomial 89, [40, 88, 17], ⟨49, true, (253159/500000)⟩⟩, ⟨.polynomial 57, [36, 6, 72], ⟨58, true, (83677/200000)⟩⟩, ⟨.polynomial 59, [92, 11, 40], ⟨17, true, (16129/50000)⟩⟩, ⟨.polynomial 60, [12, 91, 18], ⟨79, true, (3771/10000)⟩⟩, ⟨.polynomial 61, [14, 92, 18], ⟨89, true, (20619/50000)⟩⟩, ⟨.polynomial 79, [90, 26, 76], ⟨258, true, (177103/500000)⟩⟩]
def state52 : List Endpoint := [⟨258, true, (177103/500000)⟩, ⟨89, true, (20619/50000)⟩, ⟨79, true, (3771/10000)⟩, ⟨17, true, (16129/50000)⟩, ⟨58, true, (83677/200000)⟩, ⟨49, true, (253159/500000)⟩, ⟨39, true, (97103/200000)⟩, ⟨13, true, (196417/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 94, [83, 80, 14], ⟨145, true, (59071/200000)⟩⟩, ⟨.polynomial 63, [103, 35, 102, 99, 72], ⟨24, true, (88943/500000)⟩⟩, ⟨.polynomial 64, [10, 96, 8, 99, 68], ⟨36, true, (73271/500000)⟩⟩, ⟨.polynomial 65, [100, 4, 7, 97, 69], ⟨68, true, (14633/125000)⟩⟩, ⟨.polynomial 7, [102, 86, 39, 91, 67], ⟨48, true, (63169/500000)⟩⟩, ⟨.polynomial 80, [12, 56, 100, 93, 74], ⟨139, true, (39727/250000)⟩⟩, ⟨.polynomial 96, [103, 31, 100, 32, 60], ⟨569, true, (37111/200000)⟩⟩, ⟨.polynomial 97, [13, 88, 39, 93, 75], ⟨359, true, (30053/200000)⟩⟩]
def state53 : List Endpoint := [⟨359, true, (30053/200000)⟩, ⟨569, true, (37111/200000)⟩, ⟨139, true, (39727/250000)⟩, ⟨48, true, (63169/500000)⟩, ⟨68, true, (14633/125000)⟩, ⟨36, true, (73271/500000)⟩, ⟨24, true, (88943/500000)⟩, ⟨145, true, (59071/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 98, [103, 87, 9, 59, 76], ⟨189, true, (13571/125000)⟩⟩, ⟨.polynomial 22, [58, 105, 8, 109, 101, 106, 73], ⟨46, true, (24367/200000)⟩⟩, ⟨.polynomial 90, [59, 105, 9, 48, 102, 42, 78], ⟨125, true, (356133/1000000)⟩⟩, ⟨.polynomial 82, [103, 105, 101, 16, 30, 106, 84], ⟨146, true, (39799/200000)⟩⟩, ⟨.polynomial 67, [104, 14, 92, 50, 62, 107, 80], ⟨127, true, (265967/1000000)⟩⟩, ⟨.polynomial 91, [103, 15, 41, 108, 0, 107, 86], ⟨167, true, (130273/1000000)⟩⟩, ⟨.polynomial 95, [104, 15, 32, 109, 57, 108, 87], ⟨168, true, (132117/1000000)⟩⟩, ⟨.polynomial 99, [103, 17, 95, 21, 72, 110, 83], ⟨137, true, (262737/1000000)⟩⟩]
def state54 : List Endpoint := [⟨137, true, (262737/1000000)⟩, ⟨168, true, (132117/1000000)⟩, ⟨167, true, (130273/1000000)⟩, ⟨127, true, (265967/1000000)⟩, ⟨146, true, (39799/200000)⟩, ⟨125, true, (356133/1000000)⟩, ⟨46, true, (24367/200000)⟩, ⟨189, true, (13571/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 68, [101, 110, 55, 48, 42, 111, 86], ⟨156, true, (89093/500000)⟩⟩, ⟨.polynomial 83, [68, 117, 112, 36, 22, 107, 86], ⟨269, true, (117007/1000000)⟩⟩, ⟨.polynomial 69, [10, 31, 50, 60, 24, 109, 90], ⟨279, true, (182573/1000000)⟩⟩, ⟨.polynomial 92, [104, 118, 52, 112, 26, 19, 91], ⟨128, true, (253559/1000000)⟩⟩, ⟨.polynomial 84, [12, 119, 52, 113, 26, 20, 92], ⟨289, true, (251521/1000000)⟩⟩, ⟨.polynomial 27, [55, 105, 101, 29, 24, 110, 83], ⟨47, true, (74091/500000)⟩⟩, ⟨.polynomial 29, [51, 102, 106, 114, 113, 110, 81], ⟨237, true, (111161/500000)⟩⟩, ⟨.polynomial 85, [125, 104, 52, 28, 63, 109, 95], ⟨249, true, (16051/50000)⟩⟩]
def state55 : List Endpoint := [⟨249, true, (16051/50000)⟩, ⟨237, true, (111161/500000)⟩, ⟨47, true, (74091/500000)⟩, ⟨289, true, (251521/1000000)⟩, ⟨128, true, (253559/1000000)⟩, ⟨279, true, (182573/1000000)⟩, ⟨269, true, (117007/1000000)⟩, ⟨156, true, (89093/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨249, true, (16051/50000)⟩, ⟨237, true, (111161/500000)⟩, ⟨47, true, (74091/500000)⟩, ⟨289, true, (251521/1000000)⟩, ⟨128, true, (253559/1000000)⟩, ⟨279, true, (182573/1000000)⟩, ⟨269, true, (117007/1000000)⟩, ⟨156, true, (89093/500000)⟩, ⟨137, true, (262737/1000000)⟩, ⟨168, true, (132117/1000000)⟩, ⟨167, true, (130273/1000000)⟩, ⟨146, true, (39799/200000)⟩, ⟨125, true, (356133/1000000)⟩, ⟨46, true, (24367/200000)⟩, ⟨189, true, (13571/125000)⟩, ⟨359, true, (30053/200000)⟩, ⟨569, true, (37111/200000)⟩, ⟨139, true, (39727/250000)⟩, ⟨48, true, (63169/500000)⟩, ⟨68, true, (14633/125000)⟩, ⟨36, true, (73271/500000)⟩, ⟨24, true, (88943/500000)⟩, ⟨258, true, (177103/500000)⟩, ⟨79, true, (3771/10000)⟩, ⟨13, true, (196417/500000)⟩, ⟨35, true, (11089/20000)⟩, ⟨239, true, (242089/1000000)⟩, ⟨179, true, (56707/500000)⟩, ⟨78, true, (210271/1000000)⟩, ⟨37, true, (10823/31250)⟩, ⟨27, true, (107727/500000)⟩, ⟨157, true, (21871/200000)⟩, ⟨689, true, (2537/12500)⟩, ⟨469, true, (72873/250000)⟩, ⟨369, true, (123141/500000)⟩, ⟨235, true, (1276/3125)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 31, 32, 33, 34, 35, 36, 37, 38, 44, 47, 49, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [88, 31, 24, 77, 87, 70, 39], ⟨57, true, (2883/25000)⟩⟩, ⟨.polynomial 32, [89, 8, 36, 83, 26, 77, 48], ⟨25, true, (75687/250000)⟩⟩, ⟨.polynomial 32, [90, 9, 37, 84, 27, 78, 63], ⟨136, true, (153781/1000000)⟩⟩, ⟨.polynomial 86, [89, 83, 9], ⟨29, true, (303007/1000000)⟩⟩, ⟨.polynomial 87, [33, 3, 74], ⟨35, true, (17333/31250)⟩⟩, ⟨.polynomial 73, [25, 87, 2], ⟨13, true, (393323/1000000)⟩⟩, ⟨.polynomial 33, [26, 86, 40], ⟨39, true, (7591/15625)⟩⟩, ⟨.polynomial 34, [9, 6, 76], ⟨45, true, (178251/500000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (178251/500000)⟩, ⟨39, true, (7591/15625)⟩, ⟨13, true, (393323/1000000)⟩, ⟨35, true, (17333/31250)⟩, ⟨29, true, (303007/1000000)⟩, ⟨136, true, (153781/1000000)⟩, ⟨25, true, (75687/250000)⟩, ⟨57, true, (2883/25000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [21, 90, 19], ⟨14, true, (41383/100000)⟩⟩, ⟨.polynomial 93, [22, 89, 42], ⟨49, true, (506327/1000000)⟩⟩, ⟨.polynomial 36, [93, 92, 17], ⟨15, true, (182093/500000)⟩⟩, ⟨.polynomial 37, [94, 91, 27], ⟨59, true, (74311/200000)⟩⟩, ⟨.polynomial 38, [11, 40, 75], ⟨58, true, (418591/1000000)⟩⟩, ⟨.polynomial 39, [95, 32, 22], ⟨18, true, (342181/1000000)⟩⟩, ⟨.polynomial 41, [33, 94, 46], ⟨89, true, (12907/31250)⟩⟩, ⟨.polynomial 42, [16, 92, 85], ⟨235, true, (204161/500000)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (204161/500000)⟩, ⟨89, true, (12907/31250)⟩, ⟨18, true, (342181/1000000)⟩, ⟨58, true, (418591/1000000)⟩, ⟨59, true, (74311/200000)⟩, ⟨15, true, (182093/500000)⟩, ⟨49, true, (506327/1000000)⟩, ⟨14, true, (41383/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 88, [46, 61], ⟨267, true, (163347/1000000)⟩⟩, ⟨.polynomial 76, [18, 60], ⟨278, true, (10513/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [78, 94, 100, 104, 13, 2, 89], ⟨356, true, (465761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [79, 95, 101, 105, 48, 20, 27], ⟨367, true, (51521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [80, 96, 102, 106, 13, 46, 37], ⟨369, true, (123453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [81, 97, 103, 107, 23, 58, 87], ⟨467, true, (28409/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [82, 98, 104, 108, 12, 22, 60], ⟨469, true, (291699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [83, 99, 105, 109, 22, 100, 54], ⟨567, true, (50649/500000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (50649/500000)⟩, ⟨469, true, (291699/1000000)⟩, ⟨467, true, (28409/250000)⟩, ⟨369, true, (123453/500000)⟩, ⟨367, true, (51521/200000)⟩, ⟨356, true, (465761/1000000)⟩, ⟨278, true, (10513/62500)⟩, ⟨267, true, (163347/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [84, 100, 106, 110, 47, 29, 51], ⟨679, true, (36967/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [85, 101, 107, 111, 10, 28, 39], ⟨689, true, (51143/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 33, 108, 109, 47, 62, 104], ⟨246, true, (60269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [80, 34, 109, 110, 112, 49, 31], ⟨268, true, (152431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [80, 44, 108, 111, 23, 21], ⟨36, true, (29323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [81, 45, 109, 112, 16, 14], ⟨68, true, (117183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [81, 100, 107, 31, 116, 1, 113], ⟨67, true, (99621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [82, 101, 108, 32, 43, 102], ⟨157, true, (109403/1000000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (109403/1000000)⟩, ⟨67, true, (99621/1000000)⟩, ⟨68, true, (117183/1000000)⟩, ⟨36, true, (29323/200000)⟩, ⟨268, true, (152431/1000000)⟩, ⟨246, true, (60269/250000)⟩, ⟨689, true, (51143/250000)⟩, ⟨679, true, (36967/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨157, true, (109403/1000000)⟩, ⟨67, true, (99621/1000000)⟩, ⟨68, true, (117183/1000000)⟩, ⟨36, true, (29323/200000)⟩, ⟨268, true, (152431/1000000)⟩, ⟨246, true, (60269/250000)⟩, ⟨689, true, (51143/250000)⟩, ⟨679, true, (36967/200000)⟩, ⟨567, true, (50649/500000)⟩, ⟨469, true, (291699/1000000)⟩, ⟨467, true, (28409/250000)⟩, ⟨369, true, (123453/500000)⟩, ⟨367, true, (51521/200000)⟩, ⟨356, true, (465761/1000000)⟩, ⟨278, true, (10513/62500)⟩, ⟨267, true, (163347/1000000)⟩, ⟨235, true, (204161/500000)⟩, ⟨18, true, (342181/1000000)⟩, ⟨58, true, (418591/1000000)⟩, ⟨59, true, (74311/200000)⟩, ⟨15, true, (182093/500000)⟩, ⟨14, true, (41383/100000)⟩, ⟨45, true, (178251/500000)⟩, ⟨13, true, (393323/1000000)⟩, ⟨35, true, (17333/31250)⟩, ⟨29, true, (303007/1000000)⟩, ⟨136, true, (153781/1000000)⟩, ⟨25, true, (75687/250000)⟩, ⟨57, true, (2883/25000)⟩, ⟨237, true, (111161/500000)⟩, ⟨128, true, (253559/1000000)⟩, ⟨167, true, (130273/1000000)⟩, ⟨46, true, (24367/200000)⟩, ⟨359, true, (30053/200000)⟩, ⟨48, true, (63169/500000)⟩, ⟨24, true, (88943/500000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨136, false, (276011681/787512500)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 36, 42, 45, 47, 50, 53, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 0, 64, 67, 35, 27, 85], ⟨27, true, (13471/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 1, 65, 68, 83, 25, 24], ⟨37, true, (346569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 2, 66, 69, 36, 20, 19], ⟨78, true, (210993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [43, 11, 13, 70, 41, 65, 63], ⟨179, true, (56713/500000)⟩⟩, ⟨.polynomial 77, [2, 32, 72], ⟨35, true, (554889/1000000)⟩⟩, ⟨.polynomial 54, [8, 85, 31], ⟨13, true, (98349/250000)⟩⟩, ⟨.polynomial 55, [9, 84, 17], ⟨39, true, (486521/1000000)⟩⟩, ⟨.polynomial 89, [39, 85, 16], ⟨49, true, (253267/500000)⟩⟩]
def state60 : List Endpoint := [⟨49, true, (253267/500000)⟩, ⟨39, true, (486521/1000000)⟩, ⟨13, true, (98349/250000)⟩, ⟨35, true, (554889/1000000)⟩, ⟨179, true, (56713/500000)⟩, ⟨78, true, (210993/1000000)⟩, ⟨37, true, (346569/1000000)⟩, ⟨27, true, (13471/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 57, [36, 5, 69], ⟨58, true, (419313/1000000)⟩⟩, ⟨.polynomial 59, [89, 10, 40], ⟨17, true, (161447/500000)⟩⟩, ⟨.polynomial 60, [11, 88, 17], ⟨79, true, (23591/62500)⟩⟩, ⟨.polynomial 61, [13, 89, 17], ⟨89, true, (82951/200000)⟩⟩, ⟨.polynomial 79, [87, 26, 73], ⟨258, true, (11069/31250)⟩⟩, ⟨.polynomial 94, [80, 77, 13], ⟨145, true, (295403/1000000)⟩⟩, ⟨.polynomial 63, [100, 35, 99, 96, 69], ⟨24, true, (1779/10000)⟩⟩, ⟨.polynomial 64, [10, 93, 8, 96, 65], ⟨36, true, (73373/500000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (73373/500000)⟩, ⟨24, true, (1779/10000)⟩, ⟨145, true, (295403/1000000)⟩, ⟨258, true, (11069/31250)⟩, ⟨89, true, (82951/200000)⟩, ⟨79, true, (23591/62500)⟩, ⟨17, true, (161447/500000)⟩, ⟨58, true, (419313/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [97, 4, 7, 94, 66], ⟨68, true, (117529/1000000)⟩⟩, ⟨.polynomial 100, [103, 86, 11, 33, 73], ⟨123, true, (239467/1000000)⟩⟩, ⟨.polynomial 101, [104, 51, 11, 34, 74], ⟨239, true, (242593/1000000)⟩⟩, ⟨.polynomial 7, [101, 85, 41, 90, 66], ⟨48, true, (126429/1000000)⟩⟩, ⟨.polynomial 80, [14, 58, 99, 92, 73], ⟨139, true, (159057/1000000)⟩⟩, ⟨.polynomial 96, [102, 32, 99, 34, 62], ⟨569, true, (185759/1000000)⟩⟩, ⟨.polynomial 97, [15, 87, 41, 92, 74], ⟨359, true, (75251/500000)⟩⟩, ⟨.polynomial 98, [102, 86, 11, 61, 75], ⟨189, true, (54567/500000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (54567/500000)⟩, ⟨359, true, (75251/500000)⟩, ⟨569, true, (185759/1000000)⟩, ⟨139, true, (159057/1000000)⟩, ⟨48, true, (126429/1000000)⟩, ⟨239, true, (242593/1000000)⟩, ⟨123, true, (239467/1000000)⟩, ⟨68, true, (117529/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 22, [60, 104, 10, 108, 100, 105, 72], ⟨46, true, (1523/12500)⟩⟩, ⟨.polynomial 90, [61, 104, 11, 50, 101, 44, 77], ⟨125, true, (71291/200000)⟩⟩, ⟨.polynomial 67, [102, 15, 90, 51, 63, 105, 78], ⟨127, true, (13309/50000)⟩⟩, ⟨.polynomial 91, [101, 16, 42, 106, 0, 105, 84], ⟨167, true, (32597/250000)⟩⟩, ⟨.polynomial 95, [102, 16, 32, 107, 58, 106, 85], ⟨168, true, (33153/250000)⟩⟩, ⟨.polynomial 68, [98, 107, 55, 48, 42, 108, 83], ⟨156, true, (44593/250000)⟩⟩, ⟨.polynomial 83, [68, 114, 109, 35, 22, 104, 83], ⟨269, true, (117037/1000000)⟩⟩, ⟨.polynomial 69, [8, 30, 50, 60, 24, 106, 87], ⟨279, true, (45719/250000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (45719/250000)⟩, ⟨269, true, (117037/1000000)⟩, ⟨156, true, (44593/250000)⟩, ⟨168, true, (33153/250000)⟩, ⟨167, true, (32597/250000)⟩, ⟨127, true, (13309/50000)⟩, ⟨125, true, (71291/200000)⟩, ⟨46, true, (1523/12500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [101, 115, 52, 109, 26, 19, 88], ⟨128, true, (253821/1000000)⟩⟩, ⟨.polynomial 84, [10, 116, 52, 110, 26, 20, 89], ⟨289, true, (50401/200000)⟩⟩, ⟨.polynomial 27, [55, 102, 98, 29, 24, 107, 80], ⟨47, true, (37071/250000)⟩⟩, ⟨.polynomial 85, [121, 100, 51, 27, 62, 105, 91], ⟨249, true, (321209/1000000)⟩⟩, ⟨.polynomial 70, [122, 36, 30, 111, 121, 104, 75], ⟨57, true, (11541/100000)⟩⟩, ⟨.polynomial 32, [123, 7, 53, 117, 32, 111, 82], ⟨25, true, (151457/500000)⟩⟩, ⟨.polynomial 32, [124, 8, 54, 118, 33, 112, 97], ⟨136, true, (30773/200000)⟩⟩, ⟨.polynomial 102, [125, 11, 21, 40, 124, 51, 94], ⟨267, true, (163417/1000000)⟩⟩]
def state64 : List Endpoint := [⟨267, true, (163417/1000000)⟩, ⟨136, true, (30773/200000)⟩, ⟨25, true, (151457/500000)⟩, ⟨57, true, (11541/100000)⟩, ⟨249, true, (321209/1000000)⟩, ⟨47, true, (37071/250000)⟩, ⟨289, true, (50401/200000)⟩, ⟨128, true, (253821/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨267, true, (163417/1000000)⟩, ⟨136, true, (30773/200000)⟩, ⟨25, true, (151457/500000)⟩, ⟨57, true, (11541/100000)⟩, ⟨249, true, (321209/1000000)⟩, ⟨47, true, (37071/250000)⟩, ⟨289, true, (50401/200000)⟩, ⟨128, true, (253821/1000000)⟩, ⟨279, true, (45719/250000)⟩, ⟨269, true, (117037/1000000)⟩, ⟨156, true, (44593/250000)⟩, ⟨168, true, (33153/250000)⟩, ⟨167, true, (32597/250000)⟩, ⟨125, true, (71291/200000)⟩, ⟨46, true, (1523/12500)⟩, ⟨189, true, (54567/500000)⟩, ⟨359, true, (75251/500000)⟩, ⟨569, true, (185759/1000000)⟩, ⟨139, true, (159057/1000000)⟩, ⟨48, true, (126429/1000000)⟩, ⟨239, true, (242593/1000000)⟩, ⟨68, true, (117529/1000000)⟩, ⟨36, true, (73373/500000)⟩, ⟨24, true, (1779/10000)⟩, ⟨258, true, (11069/31250)⟩, ⟨79, true, (23591/62500)⟩, ⟨179, true, (56713/500000)⟩, ⟨78, true, (210993/1000000)⟩, ⟨37, true, (346569/1000000)⟩, ⟨157, true, (109403/1000000)⟩, ⟨689, true, (51143/250000)⟩, ⟨469, true, (291699/1000000)⟩, ⟨369, true, (123453/500000)⟩, ⟨235, true, (204161/500000)⟩, ⟨237, true, (111161/500000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨456, false, (53063/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 36, 37, 38, 40, 46, 49, 51, 56, 69, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 86, [82, 76, 9], ⟨29, true, (303037/1000000)⟩⟩, ⟨.polynomial 87, [29, 4, 67], ⟨35, true, (554979/1000000)⟩⟩, ⟨.polynomial 73, [24, 80, 3], ⟨13, true, (393611/1000000)⟩⟩, ⟨.polynomial 33, [25, 79, 35], ⟨39, true, (121663/250000)⟩⟩, ⟨.polynomial 34, [9, 7, 69], ⟨45, true, (178347/500000)⟩⟩, ⟨.polynomial 93, [19, 81, 36], ⟨49, true, (506539/1000000)⟩⟩, ⟨.polynomial 37, [85, 82, 23], ⟨59, true, (371759/1000000)⟩⟩, ⟨.polynomial 38, [10, 34, 66], ⟨58, true, (419403/1000000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (419403/1000000)⟩, ⟨59, true, (371759/1000000)⟩, ⟨49, true, (506539/1000000)⟩, ⟨45, true, (178347/500000)⟩, ⟨39, true, (121663/250000)⟩, ⟨13, true, (393611/1000000)⟩, ⟨35, true, (554979/1000000)⟩, ⟨29, true, (303037/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 39, [86, 29, 19], ⟨18, true, (343141/1000000)⟩⟩, ⟨.polynomial 41, [30, 85, 39], ⟨89, true, (415101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 82, 88, 92, 8, 43, 77], ⟨356, true, (46583/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [67, 83, 89, 93, 7, 31, 29], ⟨369, true, (247277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [68, 84, 90, 94, 17, 48, 74], ⟨467, true, (56829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [69, 85, 91, 95, 7, 17, 50], ⟨469, true, (58357/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [70, 86, 92, 96, 17, 87, 43], ⟨567, true, (6333/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [71, 87, 93, 97, 40, 23, 41], ⟨679, true, (184983/1000000)⟩⟩]
def state66 : List Endpoint := [⟨679, true, (184983/1000000)⟩, ⟨567, true, (6333/62500)⟩, ⟨469, true, (58357/200000)⟩, ⟨467, true, (56829/500000)⟩, ⟨369, true, (247277/1000000)⟩, ⟨356, true, (46583/100000)⟩, ⟨89, true, (415101/1000000)⟩, ⟨18, true, (343141/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [72, 88, 94, 98, 6, 22, 31], ⟨689, true, (41089/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [66, 27, 95, 96, 40, 52, 91], ⟨246, true, (120543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [67, 28, 96, 97, 99, 42, 25], ⟨268, true, (38117/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [67, 36, 95, 98, 17, 15], ⟨36, true, (146777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [68, 37, 96, 99, 12, 10], ⟨68, true, (117591/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [69, 38, 97, 100, 105, 54, 41], ⟨236, true, (158511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [69, 88, 95, 56, 104, 2, 101], ⟨67, true, (99641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [70, 89, 96, 57, 36, 90], ⟨157, true, (109443/1000000)⟩⟩]
def state67 : List Endpoint := [⟨157, true, (109443/1000000)⟩, ⟨67, true, (99641/1000000)⟩, ⟨236, true, (158511/1000000)⟩, ⟨68, true, (117591/1000000)⟩, ⟨36, true, (146777/1000000)⟩, ⟨268, true, (38117/250000)⟩, ⟨246, true, (120543/500000)⟩, ⟨689, true, (41089/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [67, 0, 86, 89, 47, 26, 107], ⟨27, true, (215573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 1, 87, 90, 105, 23, 22], ⟨37, true, (346671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 2, 88, 91, 45, 18, 17], ⟨78, true, (211349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [66, 12, 14, 92, 64, 87, 85], ⟨179, true, (14179/125000)⟩⟩, ⟨.polynomial 77, [2, 31, 94], ⟨35, true, (555081/1000000)⟩⟩, ⟨.polynomial 54, [9, 107, 30], ⟨13, true, (196821/500000)⟩⟩, ⟨.polynomial 55, [10, 106, 18], ⟨39, true, (243527/500000)⟩⟩, ⟨.polynomial 89, [45, 107, 17], ⟨49, true, (4053/8000)⟩⟩]
def state68 : List Endpoint := [⟨49, true, (4053/8000)⟩, ⟨39, true, (243527/500000)⟩, ⟨13, true, (196821/500000)⟩, ⟨35, true, (555081/1000000)⟩, ⟨179, true, (14179/125000)⟩, ⟨78, true, (211349/1000000)⟩, ⟨37, true, (346671/1000000)⟩, ⟨27, true, (215573/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨49, true, (4053/8000)⟩, ⟨39, true, (243527/500000)⟩, ⟨13, true, (196821/500000)⟩, ⟨35, true, (555081/1000000)⟩, ⟨179, true, (14179/125000)⟩, ⟨78, true, (211349/1000000)⟩, ⟨37, true, (346671/1000000)⟩, ⟨27, true, (215573/1000000)⟩, ⟨157, true, (109443/1000000)⟩, ⟨67, true, (99641/1000000)⟩, ⟨236, true, (158511/1000000)⟩, ⟨68, true, (117591/1000000)⟩, ⟨268, true, (38117/250000)⟩, ⟨246, true, (120543/500000)⟩, ⟨689, true, (41089/200000)⟩, ⟨679, true, (184983/1000000)⟩, ⟨369, true, (247277/1000000)⟩, ⟨356, true, (46583/100000)⟩, ⟨59, true, (371759/1000000)⟩, ⟨45, true, (178347/500000)⟩, ⟨29, true, (303037/1000000)⟩, ⟨267, true, (163417/1000000)⟩, ⟨136, true, (30773/200000)⟩, ⟨57, true, (11541/100000)⟩, ⟨128, true, (253821/1000000)⟩, ⟨167, true, (32597/250000)⟩, ⟨359, true, (75251/500000)⟩, ⟨258, true, (11069/31250)⟩, ⟨235, true, (204161/500000)⟩, ⟨237, true, (111161/500000)⟩, ⟨245, true, (39999/125000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨347, true, (9419/100000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (41418991531/189818750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 25, 27, 31, 32, 33, 35, 39, 44, 48, 56, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 57, [23, 5, 51], ⟨58, true, (419759/1000000)⟩⟩, ⟨.polynomial 59, [71, 10, 26], ⟨17, true, (323029/1000000)⟩⟩, ⟨.polynomial 60, [11, 70, 17], ⟨79, true, (47203/125000)⟩⟩, ⟨.polynomial 61, [14, 71, 17], ⟨89, true, (104009/250000)⟩⟩, ⟨.polynomial 94, [61, 58, 12], ⟨145, true, (295443/1000000)⟩⟩, ⟨.polynomial 64, [8, 73, 6, 76, 47], ⟨36, true, (4589/31250)⟩⟩, ⟨.polynomial 65, [77, 2, 5, 74, 48], ⟨68, true, (29443/250000)⟩⟩, ⟨.polynomial 101, [83, 33, 8, 35, 54], ⟨239, true, (242867/1000000)⟩⟩]
def state69 : List Endpoint := [⟨239, true, (242867/1000000)⟩, ⟨68, true, (29443/250000)⟩, ⟨36, true, (4589/31250)⟩, ⟨145, true, (295443/1000000)⟩, ⟨89, true, (104009/250000)⟩, ⟨79, true, (47203/125000)⟩, ⟨17, true, (323029/1000000)⟩, ⟨58, true, (419759/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 7, [80, 64, 27, 69, 47], ⟨48, true, (126467/1000000)⟩⟩, ⟨.polynomial 10, [71, 65, 70, 4, 48], ⟨148, true, (72891/500000)⟩⟩, ⟨.polynomial 80, [12, 42, 79, 72, 54], ⟨139, true, (159123/1000000)⟩⟩, ⟨.polynomial 96, [82, 27, 79, 28, 45], ⟨569, true, (92937/500000)⟩⟩, ⟨.polynomial 97, [13, 67, 30, 72, 55], ⟨359, true, (75307/500000)⟩⟩, ⟨.polynomial 98, [82, 66, 9, 45, 56], ⟨189, true, (109439/1000000)⟩⟩, ⟨.polynomial 22, [44, 84, 9, 88, 80, 85, 54], ⟨46, true, (30461/250000)⟩⟩, ⟨.polynomial 90, [45, 84, 10, 35, 81, 33, 58], ⟨125, true, (356597/1000000)⟩⟩]
def state70 : List Endpoint := [⟨125, true, (356597/1000000)⟩, ⟨46, true, (30461/250000)⟩, ⟨189, true, (109439/1000000)⟩, ⟨359, true, (75307/500000)⟩, ⟨569, true, (92937/500000)⟩, ⟨139, true, (159123/1000000)⟩, ⟨148, true, (72891/500000)⟩, ⟨48, true, (126467/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 82, [82, 84, 80, 16, 29, 85, 64], ⟨146, true, (3981/20000)⟩⟩, ⟨.polynomial 67, [83, 14, 71, 37, 48, 86, 60], ⟨127, true, (6657/25000)⟩⟩, ⟨.polynomial 91, [82, 15, 39, 87, 0, 86, 66], ⟨167, true, (130443/1000000)⟩⟩, ⟨.polynomial 95, [83, 15, 31, 88, 43, 87, 67], ⟨168, true, (132867/1000000)⟩⟩, ⟨.polynomial 99, [82, 17, 74, 21, 56, 89, 63], ⟨137, true, (263183/1000000)⟩⟩, ⟨.polynomial 68, [80, 89, 43, 39, 38, 90, 66], ⟨156, true, (89227/500000)⟩⟩, ⟨.polynomial 103, [1, 96, 20, 32, 28, 86, 68], ⟨267, true, (163517/1000000)⟩⟩, ⟨.polynomial 83, [55, 97, 92, 36, 23, 87, 67], ⟨269, true, (117049/1000000)⟩⟩]
def state71 : List Endpoint := [⟨269, true, (117049/1000000)⟩, ⟨267, true, (163517/1000000)⟩, ⟨156, true, (89227/500000)⟩, ⟨137, true, (263183/1000000)⟩, ⟨168, true, (132867/1000000)⟩, ⟨167, true, (130443/1000000)⟩, ⟨127, true, (6657/25000)⟩, ⟨146, true, (3981/20000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 69, [11, 31, 42, 53, 25, 89, 71], ⟨279, true, (91509/500000)⟩⟩, ⟨.polynomial 84, [12, 98, 43, 92, 26, 52, 72], ⟨289, true, (252253/1000000)⟩⟩, ⟨.polynomial 70, [102, 34, 28, 91, 101, 84, 59], ⟨57, true, (28863/250000)⟩⟩, ⟨.polynomial 32, [103, 5, 55, 97, 30, 91, 77], ⟨136, true, (76951/500000)⟩⟩, ⟨.polynomial 86, [102, 96, 4], ⟨29, true, (303049/1000000)⟩⟩, ⟨.polynomial 87, [35, 2, 87], ⟨35, true, (555123/1000000)⟩⟩, ⟨.polynomial 73, [24, 100, 2], ⟨13, true, (63/160)⟩⟩, ⟨.polynomial 33, [25, 99, 47], ⟨39, true, (3897/8000)⟩⟩]
def state72 : List Endpoint := [⟨39, true, (3897/8000)⟩, ⟨13, true, (63/160)⟩, ⟨35, true, (555123/1000000)⟩, ⟨29, true, (303049/1000000)⟩, ⟨136, true, (76951/500000)⟩, ⟨57, true, (28863/250000)⟩, ⟨289, true, (252253/1000000)⟩, ⟨279, true, (91509/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨39, true, (3897/8000)⟩, ⟨13, true, (63/160)⟩, ⟨35, true, (555123/1000000)⟩, ⟨29, true, (303049/1000000)⟩, ⟨136, true, (76951/500000)⟩, ⟨57, true, (28863/250000)⟩, ⟨289, true, (252253/1000000)⟩, ⟨279, true, (91509/500000)⟩, ⟨267, true, (163517/1000000)⟩, ⟨137, true, (263183/1000000)⟩, ⟨168, true, (132867/1000000)⟩, ⟨167, true, (130443/1000000)⟩, ⟨146, true, (3981/20000)⟩, ⟨125, true, (356597/1000000)⟩, ⟨46, true, (30461/250000)⟩, ⟨189, true, (109439/1000000)⟩, ⟨569, true, (92937/500000)⟩, ⟨139, true, (159123/1000000)⟩, ⟨148, true, (72891/500000)⟩, ⟨48, true, (126467/1000000)⟩, ⟨239, true, (242867/1000000)⟩, ⟨68, true, (29443/250000)⟩, ⟨79, true, (47203/125000)⟩, ⟨179, true, (14179/125000)⟩, ⟨78, true, (211349/1000000)⟩, ⟨689, true, (41089/200000)⟩, ⟨258, true, (11069/31250)⟩, ⟨235, true, (204161/500000)⟩, ⟨237, true, (111161/500000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (5604117/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 29, 36, 37, 46, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 73, 74, 75, 77, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 35, [14, 58, 12], ⟨14, true, (206947/500000)⟩⟩, ⟨.polynomial 37, [60, 57, 17], ⟨59, true, (185937/500000)⟩⟩, ⟨.polynomial 38, [7, 26, 45], ⟨58, true, (419801/1000000)⟩⟩, ⟨.polynomial 39, [61, 24, 13], ⟨18, true, (343639/1000000)⟩⟩, ⟨.polynomial 41, [25, 60, 29], ⟨89, true, (416217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 57, 63, 66, 7, 32, 54], ⟨356, true, (465861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [47, 58, 64, 67, 6, 26, 23], ⟨369, true, (9899/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [48, 59, 65, 68, 29, 14, 30], ⟨679, true, (185053/1000000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (185053/1000000)⟩, ⟨369, true, (9899/40000)⟩, ⟨356, true, (465861/1000000)⟩, ⟨89, true, (416217/1000000)⟩, ⟨18, true, (343639/1000000)⟩, ⟨58, true, (419801/1000000)⟩, ⟨59, true, (185937/500000)⟩, ⟨14, true, (206947/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [49, 60, 66, 69, 3, 14, 23], ⟨689, true, (25739/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [46, 25, 65, 68, 11, 9], ⟨36, true, (9179/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [47, 26, 66, 69, 7, 5], ⟨68, true, (29451/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [47, 59, 64, 39, 72, 1, 70], ⟨67, true, (24913/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [48, 60, 65, 40, 25, 61], ⟨157, true, (109461/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 0, 22, 61, 63, 59, 31], ⟨478, true, (493/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 1, 59, 61, 74, 16, 15], ⟨37, true, (173359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 2, 60, 62, 34, 12, 11], ⟨78, true, (52881/250000)⟩⟩]
def state74 : List Endpoint := [⟨78, true, (52881/250000)⟩, ⟨37, true, (173359/500000)⟩, ⟨478, true, (493/5000)⟩, ⟨157, true, (109461/1000000)⟩, ⟨67, true, (24913/250000)⟩, ⟨68, true, (29451/250000)⟩, ⟨36, true, (9179/62500)⟩, ⟨689, true, (25739/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 77, [1, 21, 64], ⟨35, true, (55517/100000)⟩⟩, ⟨.polynomial 54, [7, 75, 21], ⟨13, true, (196883/500000)⟩⟩, ⟨.polynomial 57, [23, 2, 61], ⟨58, true, (52497/125000)⟩⟩, ⟨.polynomial 59, [77, 7, 30], ⟨17, true, (64619/200000)⟩⟩, ⟨.polynomial 60, [8, 76, 12], ⟨79, true, (75541/200000)⟩⟩, ⟨.polynomial 61, [10, 77, 12], ⟨89, true, (104179/250000)⟩⟩, ⟨.polynomial 94, [69, 67, 9], ⟨145, true, (295461/1000000)⟩⟩, ⟨.polynomial 65, [82, 1, 4, 79, 60], ⟨68, true, (117899/1000000)⟩⟩]
def state75 : List Endpoint := [⟨68, true, (117899/1000000)⟩, ⟨145, true, (295461/1000000)⟩, ⟨89, true, (104179/250000)⟩, ⟨79, true, (75541/200000)⟩, ⟨17, true, (64619/200000)⟩, ⟨58, true, (52497/125000)⟩, ⟨13, true, (196883/500000)⟩, ⟨35, true, (55517/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨68, true, (117899/1000000)⟩, ⟨145, true, (295461/1000000)⟩, ⟨79, true, (75541/200000)⟩, ⟨17, true, (64619/200000)⟩, ⟨13, true, (196883/500000)⟩, ⟨35, true, (55517/100000)⟩, ⟨78, true, (52881/250000)⟩, ⟨478, true, (493/5000)⟩, ⟨157, true, (109461/1000000)⟩, ⟨67, true, (24913/250000)⟩, ⟨689, true, (25739/125000)⟩, ⟨369, true, (9899/40000)⟩, ⟨356, true, (465861/1000000)⟩, ⟨59, true, (185937/500000)⟩, ⟨14, true, (206947/500000)⟩, ⟨29, true, (303049/1000000)⟩, ⟨136, true, (76951/500000)⟩, ⟨267, true, (163517/1000000)⟩, ⟨258, true, (11069/31250)⟩, ⟨235, true, (204161/500000)⟩, ⟨247, true, (16749/125000)⟩, ⟨149, true, (1/5)⟩, ⟨123, false, (62999/100000)⟩, ⟨36, false, (178397/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 15, 17, 18, 22, 23, 27, 28, 32, 50, 51, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 96, [47, 11, 44, 12, 23], ⟨569, true, (92967/500000)⟩⟩, ⟨.polynomial 67, [43, 3, 35, 16, 21, 46, 28], ⟨127, true, (33291/125000)⟩⟩, ⟨.polynomial 91, [42, 4, 19, 47, 0, 46, 31], ⟨167, true, (1631/12500)⟩⟩, ⟨.polynomial 68, [40, 47, 19, 16, 15, 48, 31], ⟨156, true, (35699/200000)⟩⟩, ⟨.polynomial 27, [18, 40, 38, 9, 7, 43, 29], ⟨47, true, (148349/1000000)⟩⟩, ⟨.polynomial 70, [55, 13, 9, 46, 54, 41, 27], ⟨57, true, (115473/1000000)⟩⟩, ⟨.polynomial 32, [56, 2, 25, 52, 11, 46, 37], ⟨136, true, (153919/1000000)⟩⟩, ⟨.polynomial 37, [54, 51, 6], ⟨59, true, (185967/500000)⟩⟩]
def state76 : List Endpoint := [⟨59, true, (185967/500000)⟩, ⟨136, true, (153919/1000000)⟩, ⟨57, true, (115473/1000000)⟩, ⟨47, true, (148349/1000000)⟩, ⟨156, true, (35699/200000)⟩, ⟨167, true, (1631/12500)⟩, ⟨127, true, (33291/125000)⟩, ⟨569, true, (92967/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 38, [2, 14, 40], ⟨58, true, (419997/1000000)⟩⟩, ⟨.polynomial 104, [55, 18, 6], ⟨17, true, (80783/250000)⟩⟩, ⟨.polynomial 41, [10, 54, 20], ⟨89, true, (416811/1000000)⟩⟩, ⟨.polynomial 105, [12], ⟨134, false, (704539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [42, 52, 58, 60, 7, 32, 46], ⟨467, true, (14209/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [39, 12, 57, 60, 4, 2], ⟨68, true, (23583/200000)⟩⟩]
def state77 : List Endpoint := [⟨68, true, (23583/200000)⟩, ⟨467, true, (14209/125000)⟩, ⟨134, false, (704539/1000000)⟩, ⟨89, true, (416811/1000000)⟩, ⟨17, true, (80783/250000)⟩, ⟨58, true, (419997/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-185967/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-204161/500000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-11069/31250),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((704539/1000000),[])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-153919/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-493/5000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-80783/250000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-148349/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-14209/125000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-23583/200000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor24 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,4,5)]), (1,[(0,5,1)]), (1,[(4,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation32
def factor32 : Polynomial := [((2303/5000),[]), (-1,[0]), (-1,[3, 4]), (1,[4, 5]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), (1,[5, 6]), (-1,[5, 8])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,4,5,9) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [((32/125),[]), (-1,[0]), (-1,[3, 4]), (1,[4, 13]), (-1,[12]), (1,[0, 12])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (185967/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((185967/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (204161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((204161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (11069/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((11069/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (704539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((704539/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (153919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((153919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (493/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((493/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (80783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((80783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (148349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((148349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (14209/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((14209/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (23583/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((23583/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 4) (k := 5) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 4)
          (c := 5) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 4) (c := 5) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 4) (c := 5) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (4,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (4,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,5,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 4) (W 6) (W 7))
      norm_num [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((42237/200000),(112387/500000)), ((386687/1000000),(413311/1000000)), ((160087/200000),(827059/1000000)), ((132029/200000),(143341/200000)), ((344709/500000),(827059/1000000)), ((750917/1000000),(805187/1000000)), ((15521/125000),(172747/1000000)), ((89283/250000),(88769/200000)), ((146903/250000),(385731/500000)), ((699783/1000000),(795913/1000000)), ((465663/500000),1), ((48533/250000),(265873/1000000)), ((138047/1000000),(40731/125000)), ((11793/12500),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(468173/1000000)), ((266049/500000),(220/251)), ((23343/55000),(220/251)), ((68481/125000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((702049/1000000),1), ((45951/250000),(31657/55000)), ((31/251),(56519/125000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,4,true,(68481/125000)⟩, ⟨1,12,false,(56519/125000)⟩, ⟨2,2,true,(266049/500000)⟩, ⟨2,11,true,(45951/250000)⟩, ⟨3,1,false,(468173/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(468173/1000000)), ((155769/200000),(865741/1000000)), ((604323/1000000),(365943/500000)), ((68481/125000),(107989/125000)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((470721/1000000),(220/251)), ((465663/500000),1), ((45951/250000),(18239/40000)), ((31/251),(56519/125000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(155769/200000)⟩, ⟨4,10,true,(189331/250000)⟩, ⟨5,2,false,(865741/1000000)⟩, ⟨5,3,true,(604323/1000000)⟩, ⟨5,10,true,(465663/500000)⟩, ⟨5,11,false,(18239/40000)⟩, ⟨6,3,false,(365943/500000)⟩, ⟨7,4,false,(107989/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(468173/1000000)), ((155769/200000),(865741/1000000)), ((604323/1000000),(365943/500000)), ((68481/125000),(107989/125000)), ((123907/200000),(437197/500000)), ((123853/1000000),(340091/1000000)), ((88279/250000),(114303/200000)), ((430333/1000000),(41911/50000)), ((470721/1000000),(220/251)), ((465663/500000),1), ((45951/250000),(18239/40000)), ((31/251),(56519/125000)), ((12601/15625),1)]
def cutGroup2 : List Cut := [⟨8,13,true,(12601/15625)⟩, ⟨9,5,false,(437197/500000)⟩, ⟨10,6,true,(123853/1000000)⟩, ⟨11,5,true,(123907/200000)⟩, ⟨11,6,false,(340091/1000000)⟩, ⟨11,7,false,(114303/200000)⟩, ⟨12,8,false,(41911/50000)⟩, ⟨13,8,true,(430333/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((386687/1000000),(468173/1000000)), ((155769/200000),(865741/1000000)), ((604323/1000000),(365943/500000)), ((68481/125000),(107989/125000)), ((750917/1000000),(437197/500000)), ((15521/125000),(172747/1000000)), ((88279/250000),(114303/200000)), ((146903/250000),(41911/50000)), ((699783/1000000),(220/251)), ((465663/500000),1), ((45951/250000),(18239/40000)), ((31/251),(56519/125000)), ((12601/15625),1)]
def cutGroup3 : List Cut := [⟨14,9,true,(239383/500000)⟩, ⟨15,9,true,(279861/500000)⟩, ⟨16,9,true,(699783/1000000)⟩, ⟨17,6,true,(15521/125000)⟩, ⟨18,8,true,(146903/250000)⟩, ⟨19,1,true,(386687/1000000)⟩, ⟨19,5,true,(750917/1000000)⟩, ⟨19,6,false,(172747/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(112387/500000)), ((386687/1000000),(468173/1000000)), ((155769/200000),(865741/1000000)), ((606541/1000000),(365943/500000)), ((630059/1000000),(107989/125000)), ((750917/1000000),(437197/500000)), ((15521/125000),(172747/1000000)), ((89283/250000),(88769/200000)), ((146903/250000),(385731/500000)), ((699783/1000000),(220/251)), ((465663/500000),1), ((45951/250000),(18239/40000)), ((31/251),(56519/125000)), ((12601/15625),1)]
def cutGroup4 : List Cut := [⟨19,7,false,(88769/200000)⟩, ⟨20,4,true,(150297/250000)⟩, ⟨20,8,false,(385731/500000)⟩, ⟨21,0,false,(355609/1000000)⟩, ⟨22,0,false,(112387/500000)⟩, ⟨22,4,true,(630059/1000000)⟩, ⟨22,7,true,(89283/250000)⟩, ⟨23,3,true,(606541/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((48533/250000),(112387/500000)), ((386687/1000000),(451993/1000000)), ((160087/200000),(827059/1000000)), ((132029/200000),(365943/500000)), ((630059/1000000),(107989/125000)), ((750917/1000000),(437197/500000)), ((15521/125000),(172747/1000000)), ((89283/250000),(88769/200000)), ((146903/250000),(385731/500000)), ((699783/1000000),(220/251)), ((465663/500000),1), ((48533/250000),(265873/1000000)), ((31/251),(56519/125000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨24,13,true,(211/250)⟩, ⟨25,0,true,(48533/250000)⟩, ⟨25,1,false,(451993/1000000)⟩, ⟨25,2,true,(160087/200000)⟩, ⟨26,11,true,(48533/250000)⟩, ⟨27,2,false,(827059/1000000)⟩, ⟨27,3,true,(132029/200000)⟩, ⟨27,11,false,(265873/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((48533/250000),(112387/500000)), ((386687/1000000),(451993/1000000)), ((160087/200000),(827059/1000000)), ((132029/200000),(143341/200000)), ((344709/500000),(827059/1000000)), ((750917/1000000),(433907/500000)), ((15521/125000),(172747/1000000)), ((89283/250000),(88769/200000)), ((146903/250000),(385731/500000)), ((699783/1000000),(795913/1000000)), ((465663/500000),1), ((48533/250000),(265873/1000000)), ((138047/1000000),(106391/250000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨28,4,false,(827059/1000000)⟩, ⟨29,5,false,(433907/500000)⟩, ⟨30,12,true,(138047/1000000)⟩, ⟨31,4,true,(132029/200000)⟩, ⟨32,9,false,(795913/1000000)⟩, ⟨33,12,false,(106391/250000)⟩, ⟨34,3,false,(143341/200000)⟩, ⟨34,4,true,(344709/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨34,5,false,(805187/1000000)⟩, ⟨34,12,false,(40731/125000)⟩, ⟨34,13,true,(11793/12500)⟩, ⟨35,0,true,(42237/200000)⟩, ⟨35,1,false,(413311/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_false p hbox hs hstate77


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmpp
