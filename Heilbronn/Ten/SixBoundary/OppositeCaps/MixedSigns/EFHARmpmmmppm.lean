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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHABoundsRmpmmm

/-! The scalar contradiction of the HA/EF route Rmpmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmppm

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11984327589/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-87116510733/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21630655221/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-305273910009/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((10719413070093/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-35323/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((503187669/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-220708798371/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,5,6) true
    change 0 < sarea (W 0) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (0,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨469, false, (564528123787/1000000000000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327102806639/500000000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22172526979/62500000000)⟩, ⟨249, true, (170960175171/500000000000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (11984327589/50000000000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (564528123787/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((564528123787/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (250619185959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((250619185959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2784802173/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2784802173/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (81308208287/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((81308208287/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (15069093981/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((15069093981/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (411333399093/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((411333399093/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (8759524693/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((8759524693/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217951255727/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217951255727/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (327102806639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((327102806639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (747269/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747269/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (653833056799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((653833056799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (6542161353/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((6542161353/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (838242411329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((838242411329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (822707290607/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((822707290607/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (6542161353/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((6542161353/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6027554679/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6027554679/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1061/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1061/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (11348230547/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-11348230547/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (2215197827/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2215197827/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (22172526979/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-22172526979/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (170960175171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-170960175171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (249381960329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-249381960329/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (11984327589/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11984327589/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (1061/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-1061/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (567316991/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-567316991/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,7,9⟩
def clause : Clause := [[(-1,[23, 79]), (1,[27, 39]), (-1,[29, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [[(-1,[45, 69]), (1,[46, 59]), (-1,[49, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(-1,[14, 479]), (1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (1,[179, 45]), (-1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (-1,[249, 56]), (1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [[(1,[46, 79]), (-1,[47, 69]), (-1,[49, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(1,[47, 179]), (-1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(1,[46, 569]), (-1,[56, 469]), (-1,[69, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (1,[157, 49]), (-1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 54, 60, 59, 15], ⟨24, true, (87323/500000)⟩⟩, ⟨.polynomial 1, [64, 51, 61, 59, 16], ⟨25, true, (211443/1000000)⟩⟩, ⟨.polynomial 2, [65, 48, 62, 59, 17], ⟨27, true, (56411/500000)⟩⟩, ⟨.polynomial 3, [59, 50, 57, 55, 14], ⟨46, true, (138397/1000000)⟩⟩, ⟨.polynomial 4, [59, 25, 58, 27, 5], ⟨47, true, (18053/100000)⟩⟩, ⟨.polynomial 5, [47, 26, 46, 28, 6], ⟨247, true, (7799/50000)⟩⟩, ⟨.polynomial 6, [41, 27, 38, 29, 7], ⟨347, true, (133967/1000000)⟩⟩, ⟨.polynomial 7, [51, 29, 44, 42, 14], ⟨139, true, (231071/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (231071/1000000)⟩, ⟨347, true, (133967/1000000)⟩, ⟨247, true, (7799/50000)⟩, ⟨47, true, (18053/100000)⟩, ⟨46, true, (138397/1000000)⟩, ⟨27, true, (56411/500000)⟩, ⟨25, true, (211443/1000000)⟩, ⟨24, true, (87323/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 36, 46, 39, 17], ⟨156, true, (62923/500000)⟩⟩, ⟨.polynomial 9, [53, 61, 37, 7, 47, 67, 21], ⟨236, true, (36283/250000)⟩⟩, ⟨.polynomial 10, [33, 60, 31, 63, 32, 61, 24], ⟨179, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [56, 60, 42, 72, 55, 63, 16], ⟨36, true, (123051/1000000)⟩⟩, ⟨.polynomial 12, [47, 59, 40, 66, 46, 60, 27], ⟨146, true, (38547/250000)⟩⟩, ⟨.polynomial 13, [37, 10, 63, 7, 67, 52, 27], ⟨279, true, (34363/200000)⟩⟩, ⟨.polynomial 14, [66, 6, 61, 45, 64, 42, 30], ⟨569, true, (73961/500000)⟩⟩, ⟨.polynomial 15, [60, 38, 45, 57, 54, 50, 17], ⟨237, true, (203847/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (203847/1000000)⟩, ⟨569, true, (73961/500000)⟩, ⟨279, true, (34363/200000)⟩, ⟨146, true, (38547/250000)⟩, ⟨36, true, (123051/1000000)⟩, ⟨179, true, (112813/1000000)⟩, ⟨236, true, (36283/250000)⟩, ⟨156, true, (62923/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 1, 57, 68, 76, 42, 29], ⟨256, true, (10101/62500)⟩⟩, ⟨.polynomial 17, [16, 36, 71, 56, 77, 42, 23], ⟨57, true, (24369/200000)⟩⟩, ⟨.polynomial 18, [13, 0, 43], ⟨45, true, (3163/8000)⟩⟩, ⟨.polynomial 19, [15, 68, 6], ⟨14, true, (77117/200000)⟩⟩, ⟨.polynomial 20, [72, 69, 11], ⟨15, true, (155923/500000)⟩⟩, ⟨.polynomial 21, [73, 68, 6], ⟨59, true, (166961/500000)⟩⟩, ⟨.polynomial 22, [6, 61, 52], ⟨235, true, (389847/1000000)⟩⟩, ⟨.polynomial 23, [13, 61, 51], ⟨123, true, (82783/250000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (82783/250000)⟩, ⟨235, true, (389847/1000000)⟩, ⟨59, true, (166961/500000)⟩, ⟨15, true, (155923/500000)⟩, ⟨14, true, (77117/200000)⟩, ⟨45, true, (3163/8000)⟩, ⟨57, true, (24369/200000)⟩, ⟨256, true, (10101/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 10, 45], ⟨249, true, (84159/200000)⟩⟩, ⟨.polynomial 25, [8, 63, 16], ⟨125, true, (190231/500000)⟩⟩, ⟨.polynomial 26, [19, 53, 47], ⟨349, true, (319967/1000000)⟩⟩, ⟨.polynomial 27, [50, 48, 16], ⟨149, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [5, 36], ⟨234, true, (1269/10000)⟩⟩, ⟨.polynomial 29, [8], ⟨13, true, (155923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 66, 77, 91, 88, 7, 59], ⟨356, true, (348883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [48, 67, 78, 92, 13, 70, 50], ⟨567, true, (98563/1000000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (98563/1000000)⟩, ⟨356, true, (348883/1000000)⟩, ⟨13, true, (155923/500000)⟩, ⟨234, true, (1269/10000)⟩, ⟨149, true, (298813/1000000)⟩, ⟨349, true, (319967/1000000)⟩, ⟨125, true, (190231/500000)⟩, ⟨249, true, (84159/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [48, 60, 81, 20, 27, 25, 55], ⟨467, true, (55633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [49, 61, 82, 21, 87, 6, 5], ⟨469, true, (357997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [50, 62, 83, 22, 12, 63, 54], ⟨569, true, (153689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 26, 84, 87, 98, 12, 11], ⟨236, true, (169049/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,4, false⟩, [47, 1, 83, 88, 17, 90], ⟨46, true, (3099/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [47, 67, 76, 21, 11, 68], ⟨157, true, (28343/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [46, 63, 77, 32, 99, 1, 90], ⟨67, true, (101349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [47, 64, 78, 33, 99, 93, 17], ⟨79, true, (6947/20000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (6947/20000)⟩, ⟨67, true, (101349/1000000)⟩, ⟨157, true, (28343/250000)⟩, ⟨46, true, (3099/20000)⟩, ⟨236, true, (169049/1000000)⟩, ⟨569, true, (153689/1000000)⟩, ⟨469, true, (357997/1000000)⟩, ⟨467, true, (55633/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨79, true, (6947/20000)⟩, ⟨67, true, (101349/1000000)⟩, ⟨157, true, (28343/250000)⟩, ⟨46, true, (3099/20000)⟩, ⟨236, true, (169049/1000000)⟩, ⟨569, true, (153689/1000000)⟩, ⟨469, true, (357997/1000000)⟩, ⟨467, true, (55633/500000)⟩, ⟨567, true, (98563/1000000)⟩, ⟨356, true, (348883/1000000)⟩, ⟨13, true, (155923/500000)⟩, ⟨234, true, (1269/10000)⟩, ⟨149, true, (298813/1000000)⟩, ⟨349, true, (319967/1000000)⟩, ⟨249, true, (84159/200000)⟩, ⟨123, true, (82783/250000)⟩, ⟨235, true, (389847/1000000)⟩, ⟨14, true, (77117/200000)⟩, ⟨279, true, (34363/200000)⟩, ⟨146, true, (38547/250000)⟩, ⟨347, true, (133967/1000000)⟩, ⟨247, true, (7799/50000)⟩, ⟨24, true, (87323/500000)⟩, ⟨469, false, (564528123787/1000000000000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 26, 27, 33, 34, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 82, 83, 87, 88, 89, 92, 94, 98, 99, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [31, 44, 56, 21, 54, 12, 40], ⟨179, true, (145809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [32, 45, 57, 22, 54, 7, 6], ⟨679, true, (35609/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 43, 47, 22, 48, 21, 40], ⟨167, true, (49999/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [28, 5, 45, 47, 68, 67, 13], ⟨37, true, (164791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [29, 6, 46, 48, 15, 20, 19], ⟨237, true, (51227/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [30, 7, 47, 49, 56, 14, 51], ⟨367, true, (32599/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [30, 5, 47, 48, 28, 74, 72], ⟨27, true, (151261/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [31, 6, 48, 49, 24, 70], ⟨47, true, (100153/500000)⟩⟩]
def state5 : List Endpoint := [⟨47, true, (100153/500000)⟩, ⟨27, true, (151261/1000000)⟩, ⟨367, true, (32599/200000)⟩, ⟨237, true, (51227/250000)⟩, ⟨37, true, (164791/500000)⟩, ⟨167, true, (49999/500000)⟩, ⟨679, true, (35609/250000)⟩, ⟨179, true, (145809/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,9, false⟩, [32, 7, 49, 50, 41, 68], ⟨79, false, (127483/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [33, 8, 50, 51, 66, 23], ⟨247, true, (34123/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [34, 9, 51, 52, 62, 23], ⟨347, true, (2212/15625)⟩⟩, ⟨.polynomial 30, [12, 18], ⟨49, true, (143893/200000)⟩⟩, ⟨.polynomial 31, [15, 73, 31], ⟨14, true, (201069/500000)⟩⟩, ⟨.polynomial 32, [46, 13, 54], ⟨47, false, (397893/1000000)⟩⟩, ⟨.polynomial 33, [76, 73, 19], ⟨59, true, (339689/1000000)⟩⟩, ⟨.polynomial 34, [76, 16, 12], ⟨17, true, (294347/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (294347/1000000)⟩, ⟨59, true, (339689/1000000)⟩, ⟨47, false, (397893/1000000)⟩, ⟨14, true, (201069/500000)⟩, ⟨49, true, (143893/200000)⟩, ⟨347, true, (2212/15625)⟩, ⟨247, true, (34123/200000)⟩, ⟨79, false, (127483/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [11, 72, 64], ⟨235, true, (97727/250000)⟩⟩, ⟨.polynomial 36, [21, 72, 63], ⟨123, true, (355049/1000000)⟩⟩, ⟨.polynomial 37, [8, 36, 59], ⟨249, true, (43543/100000)⟩⟩, ⟨.polynomial 38, [8, 64, 60], ⟨349, true, (20473/62500)⟩⟩, ⟨.polynomial 39, [68, 14, 28], ⟨356, true, (177279/500000)⟩⟩, ⟨.polynomial 40, [63, 62, 20], ⟨149, true, (331809/1000000)⟩⟩, ⟨.polynomial 0, [91, 10, 88, 87, 57], ⟨24, true, (44381/250000)⟩⟩, ⟨.polynomial 41, [15, 82, 11, 24, 14], ⟨46, true, (44881/250000)⟩⟩]
def state7 : List Endpoint := [⟨46, true, (44881/250000)⟩, ⟨24, true, (44381/250000)⟩, ⟨149, true, (331809/1000000)⟩, ⟨356, true, (177279/500000)⟩, ⟨349, true, (20473/62500)⟩, ⟨249, true, (43543/100000)⟩, ⟨123, true, (355049/1000000)⟩, ⟨235, true, (97727/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [11, 65, 12, 66, 48], ⟨47, true, (104051/500000)⟩⟩, ⟨.polynomial 5, [82, 66, 6, 67, 49], ⟨247, true, (17333/100000)⟩⟩, ⟨.polynomial 6, [78, 67, 6, 68, 50], ⟨347, true, (71489/500000)⟩⟩, ⟨.polynomial 7, [9, 5, 81, 79, 57], ⟨139, true, (55383/200000)⟩⟩, ⟨.polynomial 42, [12, 69, 28, 70, 14], ⟨179, true, (4687/31250)⟩⟩, ⟨.polynomial 11, [12, 90, 78, 96, 11, 91, 57], ⟨36, true, (144299/1000000)⟩⟩, ⟨.polynomial 43, [41, 90, 82, 96, 12, 18, 60], ⟨39, true, (56041/125000)⟩⟩, ⟨.polynomial 12, [83, 90, 77, 19, 82, 91, 66], ⟨146, true, (157067/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (157067/1000000)⟩, ⟨39, true, (56041/125000)⟩, ⟨36, true, (144299/1000000)⟩, ⟨179, true, (4687/31250)⟩, ⟨139, true, (55383/200000)⟩, ⟨347, true, (71489/500000)⟩, ⟨247, true, (17333/100000)⟩, ⟨47, true, (104051/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (157067/1000000)⟩, ⟨39, true, (56041/125000)⟩, ⟨36, true, (144299/1000000)⟩, ⟨179, true, (4687/31250)⟩, ⟨139, true, (55383/200000)⟩, ⟨347, true, (71489/500000)⟩, ⟨247, true, (17333/100000)⟩, ⟨47, true, (104051/500000)⟩, ⟨46, true, (44881/250000)⟩, ⟨24, true, (44381/250000)⟩, ⟨149, true, (331809/1000000)⟩, ⟨356, true, (177279/500000)⟩, ⟨123, true, (355049/1000000)⟩, ⟨235, true, (97727/250000)⟩, ⟨59, true, (339689/1000000)⟩, ⟨49, true, (143893/200000)⟩, ⟨79, false, (127483/250000)⟩, ⟨27, true, (151261/1000000)⟩, ⟨37, true, (164791/500000)⟩, ⟨679, true, (35609/250000)⟩, ⟨67, true, (101349/1000000)⟩, ⟨469, true, (357997/1000000)⟩, ⟨234, true, (1269/10000)⟩, ⟨469, false, (564528123787/1000000000000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 23, 25, 28, 30, 33, 38, 43, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [48, 57, 45, 14, 11, 58, 34], ⟨156, true, (138447/1000000)⟩⟩, ⟨.polynomial 13, [43, 18, 15, 7, 16, 55, 34], ⟨279, true, (202689/1000000)⟩⟩, ⟨.polynomial 14, [62, 6, 59, 50, 16, 47, 37], ⟨569, true, (81533/500000)⟩⟩, ⟨.polynomial 15, [16, 44, 50, 58, 57, 53, 28], ⟨237, true, (222533/1000000)⟩⟩, ⟨.polynomial 17, [13, 42, 19, 58, 66, 47, 32], ⟨57, true, (62427/500000)⟩⟩, ⟨.polynomial 45, [60, 43, 15, 59, 57, 48, 33], ⟨157, true, (117803/1000000)⟩⟩, ⟨.polynomial 46, [28, 43, 56, 57, 18, 27, 35], ⟨369, true, (41319/200000)⟩⟩, ⟨.polynomial 47, [25, 2, 54], ⟨35, true, (136859/250000)⟩⟩]
def state9 : List Endpoint := [⟨35, true, (136859/250000)⟩, ⟨369, true, (41319/200000)⟩, ⟨157, true, (117803/1000000)⟩, ⟨57, true, (62427/500000)⟩, ⟨237, true, (222533/1000000)⟩, ⟨569, true, (81533/500000)⟩, ⟨279, true, (202689/1000000)⟩, ⟨156, true, (138447/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [10, 67, 53], ⟨13, true, (330299/1000000)⟩⟩, ⟨.polynomial 19, [17, 68, 9], ⟨14, true, (429591/1000000)⟩⟩, ⟨.polynomial 20, [70, 69, 9], ⟨15, true, (324447/1000000)⟩⟩, ⟨.polynomial 21, [71, 68, 8], ⟨59, true, (174533/500000)⟩⟩, ⟨.polynomial 22, [8, 66, 59], ⟨235, true, (408533/1000000)⟩⟩, ⟨.polynomial 49, [19, 67, 56], ⟨245, true, (35933/100000)⟩⟩, ⟨.polynomial 24, [20, 12, 54], ⟨249, true, (469019/1000000)⟩⟩, ⟨.polynomial 26, [20, 59, 55], ⟨349, true, (164489/500000)⟩⟩]
def state10 : List Endpoint := [⟨349, true, (164489/500000)⟩, ⟨249, true, (469019/1000000)⟩, ⟨245, true, (35933/100000)⟩, ⟨235, true, (408533/1000000)⟩, ⟨59, true, (174533/500000)⟩, ⟨15, true, (324447/1000000)⟩, ⟨14, true, (429591/1000000)⟩, ⟨13, true, (330299/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [57, 56, 19], ⟨149, true, (20999/62500)⟩⟩, ⟨.polynomial 28, [4, 47], ⟨234, true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [54, 69, 75, 81, 10, 5, 64], ⟨356, true, (177877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 70, 76, 82, 14, 73, 57], ⟨567, true, (99143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [55, 65, 79, 22, 27, 25, 61], ⟨467, true, (58233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 66, 80, 23, 36, 5, 4], ⟨469, true, (24127/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [54, 0, 79, 30, 54], ⟨46, false, (359211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,9, false⟩, [55, 1, 80, 31, 11, 65], ⟨569, true, (171071/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (171071/1000000)⟩, ⟨46, false, (359211/1000000)⟩, ⟨469, true, (24127/62500)⟩, ⟨467, true, (58233/500000)⟩, ⟨567, true, (99143/1000000)⟩, ⟨356, true, (177877/500000)⟩, ⟨234, true, (66491/500000)⟩, ⟨149, true, (20999/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 23, 83, 84, 88, 11, 36], ⟨236, true, (87553/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 24, 84, 85, 34, 11, 80], ⟨246, true, (124517/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [42, 45, 83, 46, 44, 27], ⟨36, true, (149213/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [43, 46, 84, 47, 34, 42], ⟨46, true, (90473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [58, 71, 82, 34, 91, 0, 88], ⟨67, true, (104853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [59, 72, 83, 35, 91, 44, 17], ⟨79, true, (355967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 73, 84, 36, 82, 13, 69], ⟨179, true, (150819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [61, 74, 85, 37, 82, 9, 7], ⟨679, true, (152107/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (152107/1000000)⟩, ⟨179, true, (150819/1000000)⟩, ⟨79, true, (355967/1000000)⟩, ⟨67, true, (104853/1000000)⟩, ⟨46, true, (90473/500000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨246, true, (124517/500000)⟩, ⟨236, true, (87553/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 69, 83, 85, 14, 82, 16], ⟨346, true, (11529/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 73, 77, 38, 78, 33, 70], ⟨167, true, (100327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 28, 75, 77, 95, 26, 25], ⟨37, true, (335491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [60, 29, 76, 78, 2, 16, 80], ⟨367, true, (165973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [60, 5, 76, 77, 26, 51], ⟨47, true, (53299/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [61, 6, 77, 78, 92, 22], ⟨247, true, (89781/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [62, 7, 78, 79, 88, 22], ⟨347, true, (3581/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [62, 7, 79, 18, 48, 102, 101], ⟨27, true, (154147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (154147/1000000)⟩, ⟨347, true, (3581/25000)⟩, ⟨247, true, (89781/500000)⟩, ⟨47, true, (53299/250000)⟩, ⟨367, true, (165973/1000000)⟩, ⟨37, true, (335491/1000000)⟩, ⟨167, true, (100327/1000000)⟩, ⟨346, true, (11529/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨27, true, (154147/1000000)⟩, ⟨347, true, (3581/25000)⟩, ⟨247, true, (89781/500000)⟩, ⟨47, true, (53299/250000)⟩, ⟨367, true, (165973/1000000)⟩, ⟨37, true, (335491/1000000)⟩, ⟨167, true, (100327/1000000)⟩, ⟨346, true, (11529/50000)⟩, ⟨679, true, (152107/1000000)⟩, ⟨179, true, (150819/1000000)⟩, ⟨79, true, (355967/1000000)⟩, ⟨67, true, (104853/1000000)⟩, ⟨46, true, (90473/500000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨246, true, (124517/500000)⟩, ⟨236, true, (87553/500000)⟩, ⟨569, true, (171071/1000000)⟩, ⟨46, false, (359211/1000000)⟩, ⟨469, true, (24127/62500)⟩, ⟨467, true, (58233/500000)⟩, ⟨567, true, (99143/1000000)⟩, ⟨234, true, (66491/500000)⟩, ⟨235, true, (408533/1000000)⟩, ⟨15, true, (324447/1000000)⟩, ⟨369, true, (41319/200000)⟩, ⟨57, true, (62427/500000)⟩, ⟨279, true, (202689/1000000)⟩, ⟨146, true, (157067/1000000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 27, 29, 33, 35, 38, 40, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [11, 19], ⟨49, true, (728169/1000000)⟩⟩, ⟨.polynomial 50, [14, 60, 25], ⟨39, true, (56101/125000)⟩⟩, ⟨.polynomial 31, [14, 63, 29], ⟨14, true, (431013/1000000)⟩⟩, ⟨.polynomial 32, [40, 13, 47], ⟨47, false, (97319/250000)⟩⟩, ⟨.polynomial 33, [66, 63, 20], ⟨59, true, (357071/1000000)⟩⟩, ⟨.polynomial 34, [66, 16, 11], ⟨17, true, (14909/50000)⟩⟩, ⟨.polynomial 36, [21, 62, 55], ⟨123, true, (180553/500000)⟩⟩, ⟨.polynomial 51, [21, 63, 34], ⟨124, true, (499101/1000000)⟩⟩]
def state14 : List Endpoint := [⟨124, true, (499101/1000000)⟩, ⟨123, true, (180553/500000)⟩, ⟨17, true, (14909/50000)⟩, ⟨59, true, (357071/1000000)⟩, ⟨47, false, (97319/250000)⟩, ⟨14, true, (431013/1000000)⟩, ⟨39, true, (56101/125000)⟩, ⟨49, true, (728169/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [10, 34, 52], ⟨249, true, (475251/1000000)⟩⟩, ⟨.polynomial 38, [10, 57, 53], ⟨349, true, (8231/25000)⟩⟩, ⟨.polynomial 39, [60, 14, 30], ⟨356, true, (89529/250000)⟩⟩, ⟨.polynomial 52, [58, 30, 31], ⟨456, true, (308609/1000000)⟩⟩, ⟨.polynomial 40, [57, 56, 21], ⟨149, true, (336819/1000000)⟩⟩, ⟨.polynomial 0, [79, 12, 77, 76, 52], ⟨24, true, (44627/250000)⟩⟩, ⟨.polynomial 53, [19, 73, 12, 25, 42], ⟨36, true, (15347/100000)⟩⟩, ⟨.polynomial 41, [18, 74, 14, 26, 43], ⟨46, true, (188609/1000000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (188609/1000000)⟩, ⟨36, true, (15347/100000)⟩, ⟨24, true, (44627/250000)⟩, ⟨149, true, (336819/1000000)⟩, ⟨456, true, (308609/1000000)⟩, ⟨356, true, (89529/250000)⟩, ⟨349, true, (8231/25000)⟩, ⟨249, true, (475251/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [13, 60, 15, 61, 45], ⟨47, true, (8603/40000)⟩⟩, ⟨.polynomial 5, [9, 61, 8, 62, 46], ⟨247, true, (180781/1000000)⟩⟩, ⟨.polynomial 6, [71, 62, 8, 63, 47], ⟨347, true, (143289/1000000)⟩⟩, ⟨.polynomial 54, [81, 37, 78, 7, 36], ⟨569, true, (179843/1000000)⟩⟩, ⟨.polynomial 42, [14, 64, 30, 65, 16], ⟨179, true, (156279/1000000)⟩⟩, ⟨.polynomial 12, [74, 80, 70, 20, 28, 81, 60], ⟨146, true, (7923/50000)⟩⟩, ⟨.polynomial 44, [73, 81, 71, 17, 11, 82, 61], ⟨156, true, (70407/500000)⟩⟩, ⟨.polynomial 13, [69, 23, 18, 5, 22, 80, 61], ⟨279, true, (212473/1000000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (212473/1000000)⟩, ⟨156, true, (70407/500000)⟩, ⟨146, true, (7923/50000)⟩, ⟨179, true, (156279/1000000)⟩, ⟨569, true, (179843/1000000)⟩, ⟨347, true, (143289/1000000)⟩, ⟨247, true, (180781/1000000)⟩, ⟨47, true, (8603/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [46, 69, 74, 16, 81, 77, 54], ⟨237, true, (56383/250000)⟩⟩, ⟨.polynomial 55, [48, 69, 19, 71, 50, 12, 62], ⟨157, true, (59623/500000)⟩⟩, ⟨.polynomial 17, [12, 69, 25, 83, 90, 73, 59], ⟨57, true, (125883/1000000)⟩⟩, ⟨.polynomial 46, [48, 69, 80, 81, 20, 45, 61], ⟨369, true, (221343/1000000)⟩⟩, ⟨.polynomial 47, [33, 1, 78], ⟨35, true, (277187/500000)⟩⟩, ⟨.polynomial 48, [14, 90, 78], ⟨13, true, (33947/100000)⟩⟩, ⟨.polynomial 56, [15, 89, 2], ⟨39, true, (467813/1000000)⟩⟩, ⟨.polynomial 19, [15, 92, 9], ⟨14, true, (440069/1000000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (440069/1000000)⟩, ⟨39, true, (467813/1000000)⟩, ⟨13, true, (33947/100000)⟩, ⟨35, true, (277187/500000)⟩, ⟨369, true, (221343/1000000)⟩, ⟨57, true, (125883/1000000)⟩, ⟨157, true, (59623/500000)⟩, ⟨237, true, (56383/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨14, true, (440069/1000000)⟩, ⟨39, true, (467813/1000000)⟩, ⟨13, true, (33947/100000)⟩, ⟨35, true, (277187/500000)⟩, ⟨369, true, (221343/1000000)⟩, ⟨57, true, (125883/1000000)⟩, ⟨157, true, (59623/500000)⟩, ⟨237, true, (56383/250000)⟩, ⟨279, true, (212473/1000000)⟩, ⟨156, true, (70407/500000)⟩, ⟨146, true, (7923/50000)⟩, ⟨179, true, (156279/1000000)⟩, ⟨569, true, (179843/1000000)⟩, ⟨347, true, (143289/1000000)⟩, ⟨247, true, (180781/1000000)⟩, ⟨47, true, (8603/40000)⟩, ⟨46, true, (188609/1000000)⟩, ⟨36, true, (15347/100000)⟩, ⟨24, true, (44627/250000)⟩, ⟨356, true, (89529/250000)⟩, ⟨123, true, (180553/500000)⟩, ⟨49, true, (728169/1000000)⟩, ⟨37, true, (335491/1000000)⟩, ⟨679, true, (152107/1000000)⟩, ⟨67, true, (104853/1000000)⟩, ⟨246, true, (124517/500000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 25, 31, 37, 40, 43, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [16, 35, 57], ⟨469, false, (278317/500000)⟩⟩, ⟨.polynomial 20, [61, 60, 10], ⟨15, true, (163407/500000)⟩⟩, ⟨.polynomial 21, [62, 59, 14], ⟨59, true, (365843/1000000)⟩⟩, ⟨.polynomial 22, [10, 58, 51], ⟨235, true, (102883/250000)⟩⟩, ⟨.polynomial 49, [18, 59, 49], ⟨245, true, (366781/1000000)⟩⟩, ⟨.polynomial 58, [30, 59, 15], ⟨124, true, (250247/500000)⟩⟩, ⟨.polynomial 24, [20, 14, 48], ⟨249, true, (243127/500000)⟩⟩, ⟨.polynomial 26, [20, 53, 49], ⟨349, true, (329289/1000000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (329289/1000000)⟩, ⟨249, true, (243127/500000)⟩, ⟨124, true, (250247/500000)⟩, ⟨245, true, (366781/1000000)⟩, ⟨235, true, (102883/250000)⟩, ⟨59, true, (365843/1000000)⟩, ⟨15, true, (163407/500000)⟩, ⟨469, false, (278317/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [51, 50, 19], ⟨149, true, (342279/1000000)⟩⟩, ⟨.polynomial 28, [5, 42], ⟨234, true, (133959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [49, 62, 67, 73, 15, 65, 51], ⟨567, true, (99341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [49, 58, 70, 28, 26, 24, 54], ⟨467, true, (58751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 59, 71, 29, 33, 4, 3], ⟨469, true, (389039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [48, 0, 70, 29, 48], ⟨46, false, (89051/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,9, false⟩, [49, 1, 71, 30, 11, 58], ⟨569, true, (18011/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [49, 24, 74, 75, 79, 11, 35], ⟨236, true, (176393/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (176393/1000000)⟩, ⟨569, true, (18011/100000)⟩, ⟨46, false, (89051/250000)⟩, ⟨469, true, (389039/1000000)⟩, ⟨467, true, (58751/500000)⟩, ⟨567, true, (99341/1000000)⟩, ⟨234, true, (133959/1000000)⟩, ⟨149, true, (342279/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [50, 25, 75, 76, 34, 11, 10], ⟨246, true, (251043/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [43, 40, 74, 41, 39, 18], ⟨36, true, (78689/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [44, 41, 75, 42, 33, 39], ⟨46, true, (23619/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [52, 64, 74, 33, 82, 0, 79], ⟨67, true, (26483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [53, 65, 75, 34, 82, 41, 17], ⟨79, true, (362293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 66, 76, 35, 73, 8, 6], ⟨679, true, (155723/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 62, 74, 76, 12, 73, 14], ⟨346, true, (5781/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 65, 69, 36, 70, 33, 63], ⟨167, true, (100487/1000000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (100487/1000000)⟩, ⟨346, true, (5781/25000)⟩, ⟨679, true, (155723/1000000)⟩, ⟨79, true, (362293/1000000)⟩, ⟨67, true, (26483/250000)⟩, ⟨46, true, (23619/125000)⟩, ⟨36, true, (78689/500000)⟩, ⟨246, true, (251043/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 30, 67, 69, 85, 27, 26], ⟨37, true, (338181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 31, 68, 70, 2, 44, 72], ⟨367, true, (33373/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [53, 37, 68, 69, 26, 47], ⟨47, true, (43351/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [54, 38, 69, 70, 21, 20], ⟨247, true, (183081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 39, 70, 71, 79, 20], ⟨347, true, (71649/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [28, 7, 71, 17, 47, 92, 91], ⟨27, true, (31237/200000)⟩⟩, ⟨.polynomial 30, [10, 18], ⟨49, true, (182571/250000)⟩⟩, ⟨.polynomial 50, [13, 88, 35], ⟨39, true, (471721/1000000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (471721/1000000)⟩, ⟨49, true, (182571/250000)⟩, ⟨27, true, (31237/200000)⟩, ⟨347, true, (71649/500000)⟩, ⟨247, true, (183081/1000000)⟩, ⟨47, true, (43351/200000)⟩, ⟨367, true, (33373/200000)⟩, ⟨37, true, (338181/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [13, 91, 42], ⟨14, true, (110103/250000)⟩⟩, ⟨.polynomial 32, [68, 12, 75], ⟨47, false, (7659/20000)⟩⟩, ⟨.polynomial 33, [94, 91, 19], ⟨59, true, (36611/100000)⟩⟩, ⟨.polynomial 34, [94, 15, 11], ⟨17, true, (299419/1000000)⟩⟩, ⟨.polynomial 36, [20, 90, 83], ⟨123, true, (362393/1000000)⟩⟩, ⟨.polynomial 51, [20, 91, 47], ⟨124, true, (502503/1000000)⟩⟩, ⟨.polynomial 37, [10, 46, 80], ⟨249, true, (244277/500000)⟩⟩, ⟨.polynomial 38, [10, 85, 81], ⟨349, true, (164649/500000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (164649/500000)⟩, ⟨249, true, (244277/500000)⟩, ⟨124, true, (502503/1000000)⟩, ⟨123, true, (362393/1000000)⟩, ⟨17, true, (299419/1000000)⟩, ⟨59, true, (36611/100000)⟩, ⟨47, false, (7659/20000)⟩, ⟨14, true, (110103/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨349, true, (164649/500000)⟩, ⟨249, true, (244277/500000)⟩, ⟨124, true, (502503/1000000)⟩, ⟨123, true, (362393/1000000)⟩, ⟨17, true, (299419/1000000)⟩, ⟨59, true, (36611/100000)⟩, ⟨47, false, (7659/20000)⟩, ⟨14, true, (110103/250000)⟩, ⟨39, true, (471721/1000000)⟩, ⟨49, true, (182571/250000)⟩, ⟨27, true, (31237/200000)⟩, ⟨47, true, (43351/200000)⟩, ⟨367, true, (33373/200000)⟩, ⟨37, true, (338181/1000000)⟩, ⟨346, true, (5781/25000)⟩, ⟨679, true, (155723/1000000)⟩, ⟨79, true, (362293/1000000)⟩, ⟨67, true, (26483/250000)⟩, ⟨246, true, (251043/1000000)⟩, ⟨46, false, (89051/250000)⟩, ⟨469, true, (389039/1000000)⟩, ⟨467, true, (58751/500000)⟩, ⟨567, true, (99341/1000000)⟩, ⟨234, true, (133959/1000000)⟩, ⟨149, true, (342279/1000000)⟩, ⟨235, true, (102883/250000)⟩, ⟨15, true, (163407/500000)⟩, ⟨57, true, (125883/1000000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 23, 26, 27, 28, 29, 30, 31, 36, 38, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [50, 12, 22], ⟨356, true, (179603/500000)⟩⟩, ⟨.polynomial 52, [48, 22, 23], ⟨456, true, (309843/1000000)⟩⟩, ⟨.polynomial 0, [68, 11, 66, 65, 41], ⟨24, true, (178747/1000000)⟩⟩, ⟨.polynomial 53, [16, 62, 11, 20, 31], ⟨36, true, (15967/100000)⟩⟩, ⟨.polynomial 41, [15, 63, 13, 21, 32], ⟨46, true, (95619/500000)⟩⟩, ⟨.polynomial 4, [12, 49, 14, 50, 34], ⟨47, true, (217211/1000000)⟩⟩, ⟨.polynomial 5, [8, 50, 7, 51, 35], ⟨247, true, (183881/1000000)⟩⟩, ⟨.polynomial 6, [60, 51, 7, 52, 36], ⟨347, true, (143299/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (143299/1000000)⟩, ⟨247, true, (183881/1000000)⟩, ⟨47, true, (217211/1000000)⟩, ⟨46, true, (95619/500000)⟩, ⟨36, true, (15967/100000)⟩, ⟨24, true, (178747/1000000)⟩, ⟨456, true, (309843/1000000)⟩, ⟨356, true, (179603/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [70, 28, 67, 6, 27], ⟨569, true, (45617/250000)⟩⟩, ⟨.polynomial 42, [13, 53, 25, 54, 15], ⟨179, true, (160697/1000000)⟩⟩, ⟨.polynomial 12, [63, 69, 59, 19, 24, 70, 49], ⟨146, true, (158773/1000000)⟩⟩, ⟨.polynomial 44, [62, 70, 60, 16, 10, 71, 50], ⟨156, true, (141959/1000000)⟩⟩, ⟨.polynomial 13, [58, 22, 17, 5, 21, 69, 50], ⟨279, true, (108523/500000)⟩⟩, ⟨.polynomial 15, [38, 58, 63, 15, 70, 66, 43], ⟨237, true, (226601/1000000)⟩⟩, ⟨.polynomial 55, [40, 58, 18, 60, 41, 38, 51], ⟨157, true, (1511/12500)⟩⟩, ⟨.polynomial 17, [12, 58, 24, 72, 79, 62, 48], ⟨57, true, (126133/1000000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (126133/1000000)⟩, ⟨157, true, (1511/12500)⟩, ⟨237, true, (226601/1000000)⟩, ⟨279, true, (108523/500000)⟩, ⟨156, true, (141959/1000000)⟩, ⟨146, true, (158773/1000000)⟩, ⟨179, true, (160697/1000000)⟩, ⟨569, true, (45617/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [39, 58, 69, 70, 19, 36, 50], ⟨369, true, (223267/1000000)⟩⟩, ⟨.polynomial 47, [30, 1, 67], ⟨35, true, (278657/500000)⟩⟩, ⟨.polynomial 48, [14, 79, 67], ⟨13, true, (34567/100000)⟩⟩, ⟨.polynomial 56, [15, 78, 2], ⟨39, true, (475937/1000000)⟩⟩, ⟨.polynomial 19, [15, 81, 9], ⟨14, true, (443011/1000000)⟩⟩, ⟨.polynomial 57, [16, 58, 80], ⟨469, false, (110801/200000)⟩⟩, ⟨.polynomial 20, [84, 83, 10], ⟨15, true, (327959/1000000)⟩⟩, ⟨.polynomial 21, [85, 82, 14], ⟨59, true, (92117/250000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (92117/250000)⟩, ⟨15, true, (327959/1000000)⟩, ⟨469, false, (110801/200000)⟩, ⟨14, true, (443011/1000000)⟩, ⟨39, true, (475937/1000000)⟩, ⟨13, true, (34567/100000)⟩, ⟨35, true, (278657/500000)⟩, ⟨369, true, (223267/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [10, 81, 74], ⟨235, true, (412601/1000000)⟩⟩, ⟨.polynomial 49, [18, 82, 72], ⟨245, true, (369881/1000000)⟩⟩, ⟨.polynomial 58, [44, 82, 15], ⟨124, true, (15713/31250)⟩⟩, ⟨.polynomial 24, [20, 14, 71], ⟨249, true, (493927/1000000)⟩⟩, ⟨.polynomial 26, [20, 76, 72], ⟨349, true, (329299/1000000)⟩⟩, ⟨.polynomial 27, [74, 73, 19], ⟨149, true, (346697/1000000)⟩⟩, ⟨.polynomial 28, [5, 65], ⟨234, true, (134307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 85, 90, 96, 15, 88, 74], ⟨567, true, (9939/100000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (9939/100000)⟩, ⟨234, true, (134307/1000000)⟩, ⟨149, true, (346697/1000000)⟩, ⟨349, true, (329299/1000000)⟩, ⟨249, true, (493927/1000000)⟩, ⟨124, true, (15713/31250)⟩, ⟨245, true, (369881/1000000)⟩, ⟨235, true, (412601/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [72, 81, 93, 28, 26, 24, 77], ⟨467, true, (117807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [73, 82, 94, 29, 42, 4, 3], ⟨469, true, (390547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [71, 0, 93, 29, 71], ⟨46, false, (44337/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 23, 96, 97, 101, 10, 38], ⟨236, true, (22091/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 24, 97, 98, 33, 10, 9], ⟨246, true, (50397/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [65, 52, 96, 54, 50, 17], ⟨36, true, (80273/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [66, 53, 97, 55, 32, 47], ⟨46, true, (191321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [74, 86, 96, 32, 104, 0, 101], ⟨67, true, (106251/1000000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (106251/1000000)⟩, ⟨46, true, (191321/1000000)⟩, ⟨36, true, (80273/500000)⟩, ⟨246, true, (50397/200000)⟩, ⟨236, true, (22091/125000)⟩, ⟨46, false, (44337/125000)⟩, ⟨469, true, (390547/1000000)⟩, ⟨467, true, (117807/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨67, true, (106251/1000000)⟩, ⟨46, true, (191321/1000000)⟩, ⟨36, true, (80273/500000)⟩, ⟨246, true, (50397/200000)⟩, ⟨236, true, (22091/125000)⟩, ⟨46, false, (44337/125000)⟩, ⟨469, true, (390547/1000000)⟩, ⟨467, true, (117807/1000000)⟩, ⟨567, true, (9939/100000)⟩, ⟨234, true, (134307/1000000)⟩, ⟨149, true, (346697/1000000)⟩, ⟨349, true, (329299/1000000)⟩, ⟨249, true, (493927/1000000)⟩, ⟨124, true, (15713/31250)⟩, ⟨235, true, (412601/1000000)⟩, ⟨59, true, (92117/250000)⟩, ⟨15, true, (327959/1000000)⟩, ⟨469, false, (110801/200000)⟩, ⟨14, true, (443011/1000000)⟩, ⟨13, true, (34567/100000)⟩, ⟨35, true, (278657/500000)⟩, ⟨369, true, (223267/1000000)⟩, ⟨57, true, (126133/1000000)⟩, ⟨157, true, (1511/12500)⟩, ⟨279, true, (108523/500000)⟩, ⟨146, true, (158773/1000000)⟩, ⟨179, true, (160697/1000000)⟩, ⟨569, true, (45617/250000)⟩, ⟨347, true, (143299/1000000)⟩, ⟨247, true, (183881/1000000)⟩, ⟨24, true, (178747/1000000)⟩, ⟨356, true, (179603/500000)⟩, ⟨49, true, (182571/250000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 37, 39, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [40, 52, 62, 29, 69, 32, 15], ⟨79, true, (363667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 53, 63, 30, 60, 7, 28], ⟨679, true, (78473/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 49, 61, 63, 11, 60, 13], ⟨346, true, (7233/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 52, 56, 31, 57, 28, 50], ⟨167, true, (100523/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 27, 54, 56, 72, 24, 23], ⟨37, true, (339707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 28, 55, 57, 2, 36, 59], ⟨367, true, (67/400)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [40, 32, 55, 56, 24, 38], ⟨47, true, (217693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [41, 33, 56, 57, 20, 19], ⟨247, true, (23117/125000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (23117/125000)⟩, ⟨47, true, (217693/1000000)⟩, ⟨367, true, (67/400)⟩, ⟨37, true, (339707/1000000)⟩, ⟨167, true, (100523/1000000)⟩, ⟨346, true, (7233/31250)⟩, ⟨679, true, (78473/500000)⟩, ⟨79, true, (363667/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [42, 34, 57, 58, 66, 19], ⟨347, true, (1433/10000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [26, 7, 58, 16, 39, 79, 78], ⟨27, true, (156843/1000000)⟩⟩, ⟨.polynomial 30, [10, 17], ⟨49, true, (182727/250000)⟩⟩, ⟨.polynomial 50, [13, 75, 32], ⟨39, true, (476813/1000000)⟩⟩, ⟨.polynomial 31, [13, 78, 37], ⟨14, true, (221547/500000)⟩⟩, ⟨.polynomial 32, [55, 12, 62], ⟨47, false, (47697/125000)⟩⟩, ⟨.polynomial 34, [80, 14, 10], ⟨17, true, (149887/500000)⟩⟩, ⟨.polynomial 36, [19, 76, 69], ⟨123, true, (45341/125000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (45341/125000)⟩, ⟨17, true, (149887/500000)⟩, ⟨47, false, (47697/125000)⟩, ⟨14, true, (221547/500000)⟩, ⟨39, true, (476813/1000000)⟩, ⟨49, true, (182727/250000)⟩, ⟨27, true, (156843/1000000)⟩, ⟨347, true, (1433/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [19, 77, 41], ⟨124, true, (251879/500000)⟩⟩, ⟨.polynomial 37, [9, 41, 66], ⟨249, true, (247491/500000)⟩⟩, ⟨.polynomial 38, [9, 71, 67], ⟨349, true, (3293/10000)⟩⟩, ⟨.polynomial 39, [74, 13, 27], ⟨356, true, (35989/100000)⟩⟩, ⟨.polynomial 52, [72, 27, 28], ⟨456, true, (310197/1000000)⟩⟩, ⟨.polynomial 0, [92, 10, 90, 89, 65], ⟨24, true, (89409/500000)⟩⟩, ⟨.polynomial 53, [17, 86, 10, 22, 55], ⟨36, true, (32261/200000)⟩⟩, ⟨.polynomial 41, [16, 87, 12, 23, 56], ⟨46, true, (47999/250000)⟩⟩]
def state30 : List Endpoint := [⟨46, true, (47999/250000)⟩, ⟨36, true, (32261/200000)⟩, ⟨24, true, (89409/500000)⟩, ⟨456, true, (310197/1000000)⟩, ⟨356, true, (35989/100000)⟩, ⟨349, true, (3293/10000)⟩, ⟨249, true, (247491/500000)⟩, ⟨124, true, (251879/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [11, 73, 13, 74, 58], ⟨47, true, (6807/31250)⟩⟩, ⟨.polynomial 5, [8, 74, 7, 75, 59], ⟨247, true, (92653/500000)⟩⟩, ⟨.polynomial 54, [93, 32, 90, 5, 31], ⟨569, true, (45933/250000)⟩⟩, ⟨.polynomial 42, [12, 76, 26, 77, 13], ⟨179, true, (161697/1000000)⟩⟩, ⟨.polynomial 12, [86, 92, 82, 17, 25, 93, 72], ⟨146, true, (39717/250000)⟩⟩, ⟨.polynomial 44, [85, 93, 83, 44, 9, 94, 73], ⟨156, true, (142303/1000000)⟩⟩, ⟨.polynomial 13, [81, 20, 45, 4, 19, 92, 73], ⟨279, true, (13663/62500)⟩⟩, ⟨.polynomial 15, [45, 81, 86, 14, 93, 89, 66], ⟨237, true, (226989/1000000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (226989/1000000)⟩, ⟨279, true, (13663/62500)⟩, ⟨156, true, (142303/1000000)⟩, ⟨146, true, (39717/250000)⟩, ⟨179, true, (161697/1000000)⟩, ⟨569, true, (45933/250000)⟩, ⟨247, true, (92653/500000)⟩, ⟨47, true, (6807/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨237, true, (226989/1000000)⟩, ⟨279, true, (13663/62500)⟩, ⟨156, true, (142303/1000000)⟩, ⟨146, true, (39717/250000)⟩, ⟨179, true, (161697/1000000)⟩, ⟨569, true, (45933/250000)⟩, ⟨247, true, (92653/500000)⟩, ⟨47, true, (6807/31250)⟩, ⟨46, true, (47999/250000)⟩, ⟨36, true, (32261/200000)⟩, ⟨24, true, (89409/500000)⟩, ⟨356, true, (35989/100000)⟩, ⟨349, true, (3293/10000)⟩, ⟨123, true, (45341/125000)⟩, ⟨17, true, (149887/500000)⟩, ⟨49, true, (182727/250000)⟩, ⟨347, true, (1433/10000)⟩, ⟨37, true, (339707/1000000)⟩, ⟨679, true, (78473/500000)⟩, ⟨67, true, (106251/1000000)⟩, ⟨246, true, (50397/200000)⟩, ⟨469, true, (390547/1000000)⟩, ⟨234, true, (134307/1000000)⟩, ⟨149, true, (346697/1000000)⟩, ⟨15, true, (327959/1000000)⟩, ⟨57, true, (126133/1000000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21, 23, 27, 30, 32, 35, 38, 41, 42, 48, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [24, 42, 14, 44, 25, 23, 35], ⟨157, true, (121813/1000000)⟩⟩, ⟨.polynomial 17, [11, 42, 16, 56, 63, 46, 32], ⟨57, true, (126207/1000000)⟩⟩, ⟨.polynomial 46, [24, 42, 53, 54, 15, 23, 34], ⟨369, true, (224081/1000000)⟩⟩, ⟨.polynomial 47, [20, 1, 51], ⟨35, true, (279457/500000)⟩⟩, ⟨.polynomial 48, [13, 63, 51], ⟨13, true, (69461/200000)⟩⟩, ⟨.polynomial 56, [14, 62, 2], ⟨39, true, (239193/500000)⟩⟩, ⟨.polynomial 19, [14, 65, 9], ⟨14, true, (55483/125000)⟩⟩, ⟨.polynomial 57, [15, 42, 64], ⟨469, false, (553247/1000000)⟩⟩]
def state32 : List Endpoint := [⟨469, false, (553247/1000000)⟩, ⟨14, true, (55483/125000)⟩, ⟨39, true, (239193/500000)⟩, ⟨13, true, (69461/200000)⟩, ⟨35, true, (279457/500000)⟩, ⟨369, true, (224081/1000000)⟩, ⟨57, true, (126207/1000000)⟩, ⟨157, true, (121813/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 20, [68, 67, 10], ⟨15, true, (328303/1000000)⟩⟩, ⟨.polynomial 21, [69, 66, 14], ⟨59, true, (92433/250000)⟩⟩, ⟨.polynomial 22, [10, 65, 58], ⟨235, true, (412989/1000000)⟩⟩, ⟨.polynomial 49, [17, 66, 56], ⟨245, true, (185653/500000)⟩⟩, ⟨.polynomial 58, [32, 66, 15], ⟨124, true, (503853/1000000)⟩⟩, ⟨.polynomial 24, [19, 14, 55], ⟨249, true, (248457/500000)⟩⟩, ⟨.polynomial 27, [57, 56, 18], ⟨149, true, (347697/1000000)⟩⟩, ⟨.polynomial 28, [4, 48], ⟨234, true, (134433/1000000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (134433/1000000)⟩, ⟨149, true, (347697/1000000)⟩, ⟨249, true, (248457/500000)⟩, ⟨124, true, (503853/1000000)⟩, ⟨245, true, (185653/500000)⟩, ⟨235, true, (412989/1000000)⟩, ⟨59, true, (92433/250000)⟩, ⟨15, true, (328303/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 68, 73, 79, 14, 71, 57], ⟨567, true, (24851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [55, 64, 76, 26, 24, 33, 60], ⟨467, true, (58947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 65, 77, 27, 33, 30, 3], ⟨469, true, (195463/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [54, 0, 76, 27, 54], ⟨46, false, (354317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [54, 22, 79, 80, 84, 9, 33], ⟨236, true, (176831/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 23, 80, 81, 31, 9, 8], ⟨246, true, (126193/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [48, 40, 79, 41, 39, 16], ⟨36, true, (5051/31250)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [49, 41, 80, 42, 30, 38], ⟨46, true, (9601/50000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (9601/50000)⟩, ⟨36, true, (5051/31250)⟩, ⟨246, true, (126193/500000)⟩, ⟨236, true, (176831/1000000)⟩, ⟨46, false, (354317/1000000)⟩, ⟨469, true, (195463/500000)⟩, ⟨467, true, (58947/500000)⟩, ⟨567, true, (24851/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [57, 69, 79, 30, 87, 0, 84], ⟨67, true, (53173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [58, 70, 80, 31, 87, 40, 15], ⟨79, true, (91069/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 71, 81, 32, 78, 7, 31], ⟨679, true, (78761/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 67, 79, 81, 11, 78, 39], ⟨346, true, (231533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 70, 74, 44, 75, 31, 68], ⟨167, true, (100533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 28, 72, 74, 90, 25, 24], ⟨37, true, (340247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 29, 73, 75, 2, 41, 77], ⟨367, true, (167863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [58, 35, 73, 74, 24, 46], ⟨47, true, (217967/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (217967/1000000)⟩, ⟨367, true, (167863/1000000)⟩, ⟨37, true, (340247/1000000)⟩, ⟨167, true, (100533/1000000)⟩, ⟨346, true, (231533/1000000)⟩, ⟨679, true, (78761/500000)⟩, ⟨79, true, (91069/250000)⟩, ⟨67, true, (53173/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [59, 36, 74, 75, 19, 18], ⟨247, true, (92841/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [25, 6, 75, 15, 43, 96, 95], ⟨27, true, (157069/1000000)⟩⟩, ⟨.polynomial 30, [9, 16], ⟨49, true, (73109/100000)⟩⟩, ⟨.polynomial 50, [12, 92, 32], ⟨39, true, (478713/1000000)⟩⟩, ⟨.polynomial 31, [12, 95, 39], ⟨14, true, (27743/62500)⟩⟩, ⟨.polynomial 32, [72, 11, 79], ⟨47, false, (380967/1000000)⟩⟩, ⟨.polynomial 34, [97, 13, 9], ⟨17, true, (299879/1000000)⟩⟩, ⟨.polynomial 36, [18, 93, 86], ⟨123, true, (362831/1000000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (362831/1000000)⟩, ⟨17, true, (299879/1000000)⟩, ⟨47, false, (380967/1000000)⟩, ⟨14, true, (27743/62500)⟩, ⟨39, true, (478713/1000000)⟩, ⟨49, true, (73109/100000)⟩, ⟨27, true, (157069/1000000)⟩, ⟨247, true, (92841/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨123, true, (362831/1000000)⟩, ⟨17, true, (299879/1000000)⟩, ⟨47, false, (380967/1000000)⟩, ⟨14, true, (27743/62500)⟩, ⟨39, true, (478713/1000000)⟩, ⟨49, true, (73109/100000)⟩, ⟨27, true, (157069/1000000)⟩, ⟨247, true, (92841/500000)⟩, ⟨47, true, (217967/1000000)⟩, ⟨367, true, (167863/1000000)⟩, ⟨37, true, (340247/1000000)⟩, ⟨346, true, (231533/1000000)⟩, ⟨679, true, (78761/500000)⟩, ⟨79, true, (91069/250000)⟩, ⟨67, true, (53173/500000)⟩, ⟨246, true, (126193/500000)⟩, ⟨46, false, (354317/1000000)⟩, ⟨469, true, (195463/500000)⟩, ⟨467, true, (58947/500000)⟩, ⟨567, true, (24851/250000)⟩, ⟨234, true, (134433/1000000)⟩, ⟨149, true, (347697/1000000)⟩, ⟨235, true, (412989/1000000)⟩, ⟨59, true, (92433/250000)⟩, ⟨15, true, (328303/1000000)⟩, ⟨57, true, (126207/1000000)⟩, ⟨279, true, (13663/62500)⟩, ⟨146, true, (39717/250000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 29, 30, 31, 38, 41, 43, 52, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [15, 58, 27], ⟨124, true, (252127/500000)⟩⟩, ⟨.polynomial 37, [8, 27, 47], ⟨249, true, (49729/100000)⟩⟩, ⟨.polynomial 39, [54, 11, 21], ⟨356, true, (360267/1000000)⟩⟩, ⟨.polynomial 52, [52, 21, 22], ⟨456, true, (155149/500000)⟩⟩, ⟨.polynomial 0, [72, 9, 70, 69, 45], ⟨24, true, (89419/500000)⟩⟩, ⟨.polynomial 53, [15, 66, 9, 19, 35], ⟨36, true, (5059/31250)⟩⟩, ⟨.polynomial 41, [14, 67, 11, 20, 36], ⟨46, true, (9611/50000)⟩⟩, ⟨.polynomial 4, [10, 53, 12, 54, 38], ⟨47, true, (43601/200000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (43601/200000)⟩, ⟨46, true, (9611/50000)⟩, ⟨36, true, (5059/31250)⟩, ⟨24, true, (89419/500000)⟩, ⟨456, true, (155149/500000)⟩, ⟨356, true, (360267/1000000)⟩, ⟨249, true, (49729/100000)⟩, ⟨124, true, (252127/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 5, [7, 54, 6, 55, 39], ⟨247, true, (92913/500000)⟩⟩, ⟨.polynomial 54, [73, 26, 70, 5, 25], ⟨569, true, (36811/200000)⟩⟩, ⟨.polynomial 42, [11, 56, 23, 57, 12], ⟨179, true, (16213/100000)⟩⟩, ⟨.polynomial 12, [66, 72, 62, 16, 22, 73, 52], ⟨146, true, (79449/500000)⟩⟩, ⟨.polynomial 44, [65, 73, 63, 35, 9, 74, 53], ⟨156, true, (17811/125000)⟩⟩, ⟨.polynomial 13, [61, 19, 36, 4, 18, 72, 53], ⟨279, true, (109641/500000)⟩⟩, ⟨.polynomial 15, [36, 61, 66, 13, 73, 69, 46], ⟨237, true, (3549/15625)⟩⟩, ⟨.polynomial 55, [39, 61, 16, 63, 40, 36, 54], ⟨157, true, (30511/250000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (30511/250000)⟩, ⟨237, true, (3549/15625)⟩, ⟨279, true, (109641/500000)⟩, ⟨156, true, (17811/125000)⟩, ⟨146, true, (79449/500000)⟩, ⟨179, true, (16213/100000)⟩, ⟨569, true, (36811/200000)⟩, ⟨247, true, (92913/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [11, 61, 21, 75, 82, 65, 51], ⟨57, true, (31557/250000)⟩⟩, ⟨.polynomial 46, [37, 61, 72, 73, 17, 34, 53], ⟨369, true, (224299/1000000)⟩⟩, ⟨.polynomial 47, [28, 1, 70], ⟨35, true, (22379/40000)⟩⟩, ⟨.polynomial 48, [13, 82, 70], ⟨13, true, (21743/62500)⟩⟩, ⟨.polynomial 56, [14, 81, 2], ⟨39, true, (479187/1000000)⟩⟩, ⟨.polynomial 19, [14, 84, 9], ⟨14, true, (222059/500000)⟩⟩, ⟨.polynomial 57, [15, 61, 83], ⟨469, false, (553023/1000000)⟩⟩, ⟨.polynomial 20, [87, 86, 10], ⟨15, true, (41061/125000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (41061/125000)⟩, ⟨469, false, (553023/1000000)⟩, ⟨14, true, (222059/500000)⟩, ⟨39, true, (479187/1000000)⟩, ⟨13, true, (21743/62500)⟩, ⟨35, true, (22379/40000)⟩, ⟨369, true, (224299/1000000)⟩, ⟨57, true, (31557/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 21, [88, 85, 14], ⟨59, true, (74011/200000)⟩⟩, ⟨.polynomial 22, [10, 84, 77], ⟨235, true, (25821/62500)⟩⟩, ⟨.polynomial 49, [17, 85, 75], ⟨245, true, (185913/500000)⟩⟩, ⟨.polynomial 58, [42, 85, 15], ⟨124, true, (126071/250000)⟩⟩, ⟨.polynomial 24, [19, 14, 74], ⟨249, true, (124527/250000)⟩⟩, ⟨.polynomial 27, [76, 75, 18], ⟨149, true, (34813/100000)⟩⟩, ⟨.polynomial 28, [4, 67], ⟨234, true, (134481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 87, 92, 98, 14, 90, 76], ⟨567, true, (6213/62500)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (6213/62500)⟩, ⟨234, true, (134481/1000000)⟩, ⟨149, true, (34813/100000)⟩, ⟨249, true, (124527/250000)⟩, ⟨124, true, (126071/250000)⟩, ⟨245, true, (185913/500000)⟩, ⟨235, true, (25821/62500)⟩, ⟨59, true, (74011/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [74, 83, 95, 26, 24, 61, 79], ⟨467, true, (737/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 84, 96, 27, 38, 61, 3], ⟨469, true, (15643/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [73, 0, 95, 27, 73], ⟨46, false, (44271/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [73, 22, 98, 99, 103, 9, 35], ⟨236, true, (88433/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [74, 23, 99, 100, 31, 9, 8], ⟨246, true, (50507/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [67, 49, 98, 51, 47, 16], ⟨36, true, (161987/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [68, 50, 99, 52, 30, 43], ⟨46, true, (192227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [76, 88, 98, 30, 106, 0, 103], ⟨67, true, (53187/500000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (53187/500000)⟩, ⟨46, true, (192227/1000000)⟩, ⟨36, true, (161987/1000000)⟩, ⟨246, true, (50507/200000)⟩, ⟨236, true, (88433/500000)⟩, ⟨46, false, (44271/125000)⟩, ⟨469, true, (15643/40000)⟩, ⟨467, true, (737/6250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨67, true, (53187/500000)⟩, ⟨46, true, (192227/1000000)⟩, ⟨36, true, (161987/1000000)⟩, ⟨246, true, (50507/200000)⟩, ⟨236, true, (88433/500000)⟩, ⟨46, false, (44271/125000)⟩, ⟨469, true, (15643/40000)⟩, ⟨467, true, (737/6250)⟩, ⟨567, true, (6213/62500)⟩, ⟨234, true, (134481/1000000)⟩, ⟨149, true, (34813/100000)⟩, ⟨249, true, (124527/250000)⟩, ⟨124, true, (126071/250000)⟩, ⟨235, true, (25821/62500)⟩, ⟨59, true, (74011/200000)⟩, ⟨15, true, (41061/125000)⟩, ⟨469, false, (553023/1000000)⟩, ⟨14, true, (222059/500000)⟩, ⟨13, true, (21743/62500)⟩, ⟨35, true, (22379/40000)⟩, ⟨369, true, (224299/1000000)⟩, ⟨57, true, (31557/250000)⟩, ⟨157, true, (30511/250000)⟩, ⟨279, true, (109641/500000)⟩, ⟨146, true, (79449/500000)⟩, ⟨179, true, (16213/100000)⟩, ⟨569, true, (36811/200000)⟩, ⟨247, true, (92913/500000)⟩, ⟨24, true, (89419/500000)⟩, ⟨356, true, (360267/1000000)⟩, ⟨49, true, (73109/100000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 35, 37, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [40, 52, 62, 27, 69, 30, 14], ⟨79, true, (45557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 53, 63, 28, 60, 7, 27], ⟨679, true, (157697/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 49, 61, 63, 11, 60, 33], ⟨346, true, (231563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 52, 56, 35, 57, 27, 50], ⟨167, true, (100537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 26, 54, 56, 72, 23, 22], ⟨37, true, (170219/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 27, 55, 57, 2, 34, 59], ⟨367, true, (16799/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [40, 31, 55, 56, 23, 36], ⟨47, true, (3407/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [41, 32, 56, 57, 19, 18], ⟨247, true, (2906/15625)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (2906/15625)⟩, ⟨47, true, (3407/15625)⟩, ⟨367, true, (16799/100000)⟩, ⟨37, true, (170219/500000)⟩, ⟨167, true, (100537/1000000)⟩, ⟨346, true, (231563/1000000)⟩, ⟨679, true, (157697/1000000)⟩, ⟨79, true, (45557/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [24, 6, 57, 15, 36, 78, 77], ⟨27, true, (157137/1000000)⟩⟩, ⟨.polynomial 30, [9, 16], ⟨49, true, (91393/125000)⟩⟩, ⟨.polynomial 50, [12, 74, 30], ⟨39, true, (239643/500000)⟩⟩, ⟨.polynomial 31, [12, 77, 35], ⟨14, true, (3553/8000)⟩⟩, ⟨.polynomial 32, [54, 11, 61], ⟨47, false, (380787/1000000)⟩⟩, ⟨.polynomial 34, [79, 13, 9], ⟨17, true, (299911/1000000)⟩⟩, ⟨.polynomial 36, [18, 75, 68], ⟨123, true, (181433/500000)⟩⟩, ⟨.polynomial 51, [18, 76, 39], ⟨124, true, (504433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (504433/1000000)⟩, ⟨123, true, (181433/500000)⟩, ⟨17, true, (299911/1000000)⟩, ⟨47, false, (380787/1000000)⟩, ⟨14, true, (3553/8000)⟩, ⟨39, true, (239643/500000)⟩, ⟨49, true, (91393/125000)⟩, ⟨27, true, (157137/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [8, 39, 65], ⟨249, true, (249133/500000)⟩⟩, ⟨.polynomial 39, [72, 11, 25], ⟨356, true, (180199/500000)⟩⟩, ⟨.polynomial 52, [70, 25, 26], ⟨456, true, (38791/125000)⟩⟩, ⟨.polynomial 0, [90, 9, 88, 87, 63], ⟨24, true, (35769/200000)⟩⟩, ⟨.polynomial 53, [15, 84, 9, 20, 53], ⟨36, true, (162069/1000000)⟩⟩, ⟨.polynomial 41, [14, 85, 11, 21, 54], ⟨46, true, (96143/500000)⟩⟩, ⟨.polynomial 4, [10, 71, 12, 72, 56], ⟨47, true, (218059/1000000)⟩⟩, ⟨.polynomial 5, [7, 72, 6, 73, 57], ⟨247, true, (186041/1000000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (186041/1000000)⟩, ⟨47, true, (218059/1000000)⟩, ⟨46, true, (96143/500000)⟩, ⟨36, true, (162069/1000000)⟩, ⟨24, true, (35769/200000)⟩, ⟨456, true, (38791/125000)⟩, ⟨356, true, (180199/500000)⟩, ⟨249, true, (249133/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [91, 30, 88, 5, 29], ⟨569, true, (184179/1000000)⟩⟩, ⟨.polynomial 42, [11, 74, 24, 75, 12], ⟨179, true, (162259/1000000)⟩⟩, ⟨.polynomial 12, [84, 90, 80, 16, 23, 91, 70], ⟨146, true, (158907/1000000)⟩⟩, ⟨.polynomial 44, [83, 91, 81, 41, 9, 92, 71], ⟨156, true, (142539/1000000)⟩⟩, ⟨.polynomial 13, [79, 19, 42, 4, 18, 90, 71], ⟨279, true, (439/2000)⟩⟩, ⟨.polynomial 15, [42, 79, 84, 13, 91, 87, 64], ⟨237, true, (227191/1000000)⟩⟩, ⟨.polynomial 55, [45, 79, 16, 81, 51, 40, 72], ⟨157, true, (61071/500000)⟩⟩, ⟨.polynomial 17, [11, 79, 21, 93, 100, 83, 69], ⟨57, true, (25247/200000)⟩⟩]
def state45 : List Endpoint := [⟨57, true, (25247/200000)⟩, ⟨157, true, (61071/500000)⟩, ⟨237, true, (227191/1000000)⟩, ⟨279, true, (439/2000)⟩, ⟨156, true, (142539/1000000)⟩, ⟨146, true, (158907/1000000)⟩, ⟨179, true, (162259/1000000)⟩, ⟨569, true, (184179/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨57, true, (25247/200000)⟩, ⟨157, true, (61071/500000)⟩, ⟨237, true, (227191/1000000)⟩, ⟨279, true, (439/2000)⟩, ⟨156, true, (142539/1000000)⟩, ⟨146, true, (158907/1000000)⟩, ⟨179, true, (162259/1000000)⟩, ⟨569, true, (184179/1000000)⟩, ⟨247, true, (186041/1000000)⟩, ⟨47, true, (218059/1000000)⟩, ⟨46, true, (96143/500000)⟩, ⟨36, true, (162069/1000000)⟩, ⟨24, true, (35769/200000)⟩, ⟨356, true, (180199/500000)⟩, ⟨123, true, (181433/500000)⟩, ⟨49, true, (91393/125000)⟩, ⟨37, true, (170219/500000)⟩, ⟨679, true, (157697/1000000)⟩, ⟨67, true, (53187/500000)⟩, ⟨246, true, (50507/200000)⟩, ⟨469, true, (15643/40000)⟩, ⟨234, true, (134481/1000000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨349, false, (81308208287/100000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 22, 27, 30, 32, 35, 38, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [21, 38, 49, 50, 14, 20, 30], ⟨369, true, (224381/1000000)⟩⟩, ⟨.polynomial 47, [17, 1, 47], ⟨35, true, (559673/1000000)⟩⟩, ⟨.polynomial 48, [13, 59, 47], ⟨13, true, (348069/1000000)⟩⟩, ⟨.polynomial 56, [14, 58, 2], ⟨39, true, (9589/20000)⟩⟩, ⟨.polynomial 19, [14, 61, 9], ⟨14, true, (444193/1000000)⟩⟩, ⟨.polynomial 57, [15, 38, 60], ⟨469, false, (552957/1000000)⟩⟩, ⟨.polynomial 20, [64, 63, 10], ⟨15, true, (328539/1000000)⟩⟩, ⟨.polynomial 21, [65, 62, 14], ⟨59, true, (370179/1000000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (370179/1000000)⟩, ⟨15, true, (328539/1000000)⟩, ⟨469, false, (552957/1000000)⟩, ⟨14, true, (444193/1000000)⟩, ⟨39, true, (9589/20000)⟩, ⟨13, true, (348069/1000000)⟩, ⟨35, true, (559673/1000000)⟩, ⟨369, true, (224381/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [10, 61, 54], ⟨235, true, (413191/1000000)⟩⟩, ⟨.polynomial 49, [17, 62, 52], ⟨245, true, (372041/1000000)⟩⟩, ⟨.polynomial 58, [29, 62, 15], ⟨124, true, (252221/500000)⟩⟩, ⟨.polynomial 24, [19, 14, 51], ⟨249, true, (498541/1000000)⟩⟩, ⟨.polynomial 27, [53, 52, 18], ⟨149, true, (348259/1000000)⟩⟩, ⟨.polynomial 28, [4, 44], ⟨234, true, (134499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [51, 64, 69, 75, 14, 67, 53], ⟨567, true, (99409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [51, 60, 72, 26, 24, 38, 56], ⟨467, true, (14741/125000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (14741/125000)⟩, ⟨567, true, (99409/1000000)⟩, ⟨234, true, (134499/1000000)⟩, ⟨149, true, (348259/1000000)⟩, ⟨249, true, (498541/1000000)⟩, ⟨124, true, (252221/500000)⟩, ⟨245, true, (372041/1000000)⟩, ⟨235, true, (413191/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 61, 73, 27, 31, 38, 3], ⟨469, true, (4889/12500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [50, 0, 72, 27, 50], ⟨46, false, (354123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [50, 22, 75, 76, 80, 9, 32], ⟨236, true, (176879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 23, 76, 77, 31, 9, 8], ⟨246, true, (252593/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [44, 37, 75, 38, 36, 16], ⟨36, true, (162103/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [45, 38, 76, 39, 30, 36], ⟨46, true, (6009/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [53, 65, 75, 30, 83, 0, 80], ⟨67, true, (53191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [54, 66, 76, 31, 83, 38, 15], ⟨79, true, (14581/40000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (14581/40000)⟩, ⟨67, true, (53191/500000)⟩, ⟨46, true, (6009/31250)⟩, ⟨36, true, (162103/1000000)⟩, ⟨246, true, (252593/1000000)⟩, ⟨236, true, (176879/1000000)⟩, ⟨46, false, (354123/1000000)⟩, ⟨469, true, (4889/12500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [55, 67, 77, 32, 74, 7, 31], ⟨679, true, (31553/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 63, 75, 77, 11, 74, 47], ⟨346, true, (115787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 66, 70, 49, 71, 31, 64], ⟨167, true, (50269/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 28, 68, 70, 86, 25, 24], ⟨37, true, (340501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 29, 69, 71, 2, 41, 73], ⟨367, true, (84019/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [54, 35, 69, 70, 24, 44], ⟨47, true, (27259/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [55, 36, 70, 71, 19, 18], ⟨247, true, (186093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [25, 6, 71, 15, 43, 92, 91], ⟨27, true, (3929/25000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (3929/25000)⟩, ⟨247, true, (186093/1000000)⟩, ⟨47, true, (27259/125000)⟩, ⟨367, true, (84019/500000)⟩, ⟨37, true, (340501/1000000)⟩, ⟨167, true, (50269/500000)⟩, ⟨346, true, (115787/500000)⟩, ⟨679, true, (31553/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [9, 16], ⟨49, true, (18279/25000)⟩⟩, ⟨.polynomial 50, [12, 88, 32], ⟨39, true, (119871/250000)⟩⟩, ⟨.polynomial 31, [12, 91, 39], ⟨14, true, (88839/200000)⟩⟩, ⟨.polynomial 32, [68, 11, 75], ⟨47, false, (190359/500000)⟩⟩, ⟨.polynomial 34, [93, 13, 9], ⟨17, true, (3749/12500)⟩⟩, ⟨.polynomial 36, [18, 89, 82], ⟨123, true, (362879/1000000)⟩⟩, ⟨.polynomial 51, [18, 90, 43], ⟨124, true, (1009/2000)⟩⟩, ⟨.polynomial 37, [8, 42, 79], ⟨249, true, (498593/1000000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (498593/1000000)⟩, ⟨124, true, (1009/2000)⟩, ⟨123, true, (362879/1000000)⟩, ⟨17, true, (3749/12500)⟩, ⟨47, false, (190359/500000)⟩, ⟨14, true, (88839/200000)⟩, ⟨39, true, (119871/250000)⟩, ⟨49, true, (18279/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨249, true, (498593/1000000)⟩, ⟨124, true, (1009/2000)⟩, ⟨123, true, (362879/1000000)⟩, ⟨17, true, (3749/12500)⟩, ⟨47, false, (190359/500000)⟩, ⟨14, true, (88839/200000)⟩, ⟨39, true, (119871/250000)⟩, ⟨49, true, (18279/25000)⟩, ⟨27, true, (3929/25000)⟩, ⟨47, true, (27259/125000)⟩, ⟨367, true, (84019/500000)⟩, ⟨37, true, (340501/1000000)⟩, ⟨167, true, (50269/500000)⟩, ⟨346, true, (115787/500000)⟩, ⟨679, true, (31553/200000)⟩, ⟨79, true, (14581/40000)⟩, ⟨67, true, (53191/500000)⟩, ⟨246, true, (252593/1000000)⟩, ⟨46, false, (354123/1000000)⟩, ⟨469, true, (4889/12500)⟩, ⟨467, true, (14741/125000)⟩, ⟨567, true, (99409/1000000)⟩, ⟨234, true, (134499/1000000)⟩, ⟨149, true, (348259/1000000)⟩, ⟨235, true, (413191/1000000)⟩, ⟨59, true, (370179/1000000)⟩, ⟨15, true, (328539/1000000)⟩, ⟨57, true, (25247/200000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 31, 32, 33, 40, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 39, [50, 10, 21], ⟨356, true, (360447/1000000)⟩⟩, ⟨.polynomial 52, [49, 21, 22], ⟨456, true, (310337/1000000)⟩⟩, ⟨.polynomial 0, [68, 9, 66, 65, 42], ⟨24, true, (89423/500000)⟩⟩, ⟨.polynomial 53, [14, 62, 9, 19, 33], ⟨36, true, (162129/1000000)⟩⟩, ⟨.polynomial 41, [13, 63, 11, 20, 34], ⟨46, true, (38461/200000)⟩⟩, ⟨.polynomial 4, [10, 50, 12, 51, 36], ⟨47, true, (8723/40000)⟩⟩, ⟨.polynomial 5, [7, 51, 6, 52, 37], ⟨247, true, (93057/500000)⟩⟩, ⟨.polynomial 54, [69, 26, 66, 5, 25], ⟨569, true, (184217/1000000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (184217/1000000)⟩, ⟨247, true, (93057/500000)⟩, ⟨47, true, (8723/40000)⟩, ⟨46, true, (38461/200000)⟩, ⟨36, true, (162129/1000000)⟩, ⟨24, true, (89423/500000)⟩, ⟨456, true, (310337/1000000)⟩, ⟨356, true, (360447/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [11, 53, 23, 54, 12], ⟨179, true, (162307/1000000)⟩⟩, ⟨.polynomial 12, [62, 68, 58, 16, 22, 69, 49], ⟨146, true, (15891/100000)⟩⟩, ⟨.polynomial 44, [61, 69, 59, 35, 9, 70, 50], ⟨156, true, (142559/1000000)⟩⟩, ⟨.polynomial 13, [58, 19, 36, 4, 18, 68, 50], ⟨279, true, (109789/500000)⟩⟩, ⟨.polynomial 15, [36, 58, 62, 13, 69, 65, 44], ⟨237, true, (227211/1000000)⟩⟩, ⟨.polynomial 55, [39, 58, 16, 60, 40, 36, 51], ⟨157, true, (122171/1000000)⟩⟩, ⟨.polynomial 17, [11, 58, 21, 71, 78, 62, 48], ⟨57, true, (31559/250000)⟩⟩, ⟨.polynomial 46, [37, 58, 68, 69, 17, 34, 50], ⟨369, true, (28051/125000)⟩⟩]
def state52 : List Endpoint := [⟨369, true, (28051/125000)⟩, ⟨57, true, (31559/250000)⟩, ⟨157, true, (122171/1000000)⟩, ⟨237, true, (227211/1000000)⟩, ⟨279, true, (109789/500000)⟩, ⟨156, true, (142559/1000000)⟩, ⟨146, true, (15891/100000)⟩, ⟨179, true, (162307/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [27, 1, 66], ⟨35, true, (559737/1000000)⟩⟩, ⟨.polynomial 48, [13, 78, 66], ⟨13, true, (348129/1000000)⟩⟩, ⟨.polynomial 56, [14, 77, 2], ⟨39, true, (479537/1000000)⟩⟩, ⟨.polynomial 19, [14, 80, 9], ⟨14, true, (88843/200000)⟩⟩, ⟨.polynomial 57, [15, 58, 79], ⟨469, false, (276469/500000)⟩⟩, ⟨.polynomial 21, [83, 80, 13], ⟨59, true, (370217/1000000)⟩⟩, ⟨.polynomial 22, [9, 79, 72], ⟨235, true, (413211/1000000)⟩⟩, ⟨.polynomial 49, [16, 80, 71], ⟨245, true, (186057/500000)⟩⟩]
def state53 : List Endpoint := [⟨245, true, (186057/500000)⟩, ⟨235, true, (413211/1000000)⟩, ⟨59, true, (370217/1000000)⟩, ⟨469, false, (276469/500000)⟩, ⟨14, true, (88843/200000)⟩, ⟨39, true, (479537/1000000)⟩, ⟨13, true, (348129/1000000)⟩, ⟨35, true, (559737/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [41, 80, 14], ⟨124, true, (504503/1000000)⟩⟩, ⟨.polynomial 24, [18, 13, 70], ⟨249, true, (124673/250000)⟩⟩, ⟨.polynomial 27, [72, 71, 17], ⟨149, true, (348307/1000000)⟩⟩, ⟨.polynomial 28, [4, 63], ⟨234, true, (26901/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 82, 87, 93, 13, 85, 72], ⟨567, true, (9941/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [70, 78, 90, 25, 23, 58, 75], ⟨467, true, (11793/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [71, 79, 91, 26, 37, 58, 3], ⟨469, true, (12223/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [69, 0, 90, 26, 69], ⟨46, false, (354107/1000000)⟩⟩]
def state54 : List Endpoint := [⟨46, false, (354107/1000000)⟩, ⟨469, true, (12223/31250)⟩, ⟨467, true, (11793/100000)⟩, ⟨567, true, (9941/100000)⟩, ⟨234, true, (26901/200000)⟩, ⟨149, true, (348307/1000000)⟩, ⟨249, true, (124673/250000)⟩, ⟨124, true, (504503/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [69, 21, 93, 94, 98, 9, 34], ⟨236, true, (44221/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [70, 22, 94, 95, 30, 9, 8], ⟨246, true, (252613/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [64, 48, 93, 50, 45, 15], ⟨36, true, (8107/50000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [65, 49, 94, 51, 29, 42], ⟨46, true, (96153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [72, 84, 93, 29, 101, 0, 98], ⟨67, true, (6649/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [73, 85, 94, 30, 101, 44, 15], ⟨79, true, (364547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [74, 86, 95, 31, 92, 7, 30], ⟨679, true, (157787/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [72, 82, 93, 95, 11, 92, 67], ⟨346, true, (231577/1000000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (231577/1000000)⟩, ⟨679, true, (157787/1000000)⟩, ⟨79, true, (364547/1000000)⟩, ⟨67, true, (6649/62500)⟩, ⟨46, true, (96153/500000)⟩, ⟨36, true, (8107/50000)⟩, ⟨246, true, (252613/1000000)⟩, ⟨236, true, (44221/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨346, true, (231577/1000000)⟩, ⟨679, true, (157787/1000000)⟩, ⟨79, true, (364547/1000000)⟩, ⟨67, true, (6649/62500)⟩, ⟨46, true, (96153/500000)⟩, ⟨36, true, (8107/50000)⟩, ⟨246, true, (252613/1000000)⟩, ⟨236, true, (44221/250000)⟩, ⟨46, false, (354107/1000000)⟩, ⟨469, true, (12223/31250)⟩, ⟨467, true, (11793/100000)⟩, ⟨567, true, (9941/100000)⟩, ⟨249, true, (124673/250000)⟩, ⟨124, true, (504503/1000000)⟩, ⟨235, true, (413211/1000000)⟩, ⟨59, true, (370217/1000000)⟩, ⟨469, false, (276469/500000)⟩, ⟨14, true, (88843/200000)⟩, ⟨13, true, (348129/1000000)⟩, ⟨35, true, (559737/1000000)⟩, ⟨369, true, (28051/125000)⟩, ⟨157, true, (122171/1000000)⟩, ⟨279, true, (109789/500000)⟩, ⟨146, true, (15891/100000)⟩, ⟨179, true, (162307/1000000)⟩, ⟨24, true, (89423/500000)⟩, ⟨356, true, (360447/1000000)⟩, ⟨49, true, (18279/25000)⟩, ⟨167, true, (50269/500000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22, 23, 24, 26, 28, 30, 31, 37, 39, 47, 52, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 21, 43, 45, 60, 19, 18], ⟨37, true, (170261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 22, 44, 46, 1, 27, 47], ⟨367, true, (84027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [34, 26, 44, 45, 19, 29], ⟨47, true, (218079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [35, 27, 45, 46, 16, 15], ⟨247, true, (186133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [20, 5, 46, 14, 29, 66, 65], ⟨27, true, (78583/500000)⟩⟩, ⟨.polynomial 30, [8, 15], ⟨49, true, (182791/250000)⟩⟩, ⟨.polynomial 50, [11, 62, 26], ⟨39, true, (119887/250000)⟩⟩, ⟨.polynomial 31, [11, 65, 30], ⟨14, true, (55527/125000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (55527/125000)⟩, ⟨39, true, (119887/250000)⟩, ⟨49, true, (182791/250000)⟩, ⟨27, true, (78583/500000)⟩, ⟨247, true, (186133/1000000)⟩, ⟨47, true, (218079/1000000)⟩, ⟨367, true, (84027/500000)⟩, ⟨37, true, (170261/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 32, [45, 10, 50], ⟨47, false, (47587/125000)⟩⟩, ⟨.polynomial 34, [67, 12, 37], ⟨17, true, (149961/500000)⟩⟩, ⟨.polynomial 36, [17, 63, 56], ⟨123, true, (90721/250000)⟩⟩, ⟨.polynomial 51, [17, 64, 34], ⟨124, true, (504523/1000000)⟩⟩, ⟨.polynomial 37, [8, 34, 54], ⟨249, true, (498711/1000000)⟩⟩, ⟨.polynomial 39, [60, 11, 24], ⟨356, true, (22529/62500)⟩⟩, ⟨.polynomial 52, [59, 24, 25], ⟨456, true, (15517/50000)⟩⟩, ⟨.polynomial 0, [78, 9, 76, 75, 54], ⟨24, true, (178847/1000000)⟩⟩]
def state57 : List Endpoint := [⟨24, true, (178847/1000000)⟩, ⟨456, true, (15517/50000)⟩, ⟨356, true, (22529/62500)⟩, ⟨249, true, (498711/1000000)⟩, ⟨124, true, (504523/1000000)⟩, ⟨123, true, (90721/250000)⟩, ⟨17, true, (149961/500000)⟩, ⟨47, false, (47587/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [15, 72, 9, 19, 47], ⟨36, true, (40537/250000)⟩⟩, ⟨.polynomial 41, [14, 73, 11, 20, 48], ⟨46, true, (19231/100000)⟩⟩, ⟨.polynomial 4, [10, 60, 12, 61, 50], ⟨47, true, (1363/6250)⟩⟩, ⟨.polynomial 5, [7, 61, 6, 62, 51], ⟨247, true, (9307/50000)⟩⟩, ⟨.polynomial 54, [79, 29, 76, 5, 28], ⟨569, true, (18423/100000)⟩⟩, ⟨.polynomial 42, [11, 63, 23, 64, 12], ⟨179, true, (81161/500000)⟩⟩, ⟨.polynomial 12, [72, 78, 68, 16, 22, 79, 61], ⟨146, true, (158911/1000000)⟩⟩, ⟨.polynomial 44, [71, 79, 69, 38, 9, 80, 62], ⟨156, true, (28513/200000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (28513/200000)⟩, ⟨146, true, (158911/1000000)⟩, ⟨179, true, (81161/500000)⟩, ⟨569, true, (18423/100000)⟩, ⟨247, true, (9307/50000)⟩, ⟨47, true, (1363/6250)⟩, ⟨46, true, (19231/100000)⟩, ⟨36, true, (40537/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨156, true, (28513/200000)⟩, ⟨146, true, (158911/1000000)⟩, ⟨179, true, (81161/500000)⟩, ⟨569, true, (18423/100000)⟩, ⟨247, true, (9307/50000)⟩, ⟨47, true, (1363/6250)⟩, ⟨46, true, (19231/100000)⟩, ⟨36, true, (40537/250000)⟩, ⟨24, true, (178847/1000000)⟩, ⟨124, true, (504523/1000000)⟩, ⟨123, true, (90721/250000)⟩, ⟨49, true, (182791/250000)⟩, ⟨27, true, (78583/500000)⟩, ⟨679, true, (157787/1000000)⟩, ⟨67, true, (6649/62500)⟩, ⟨246, true, (252613/1000000)⟩, ⟨567, true, (9941/100000)⟩, ⟨235, true, (413211/1000000)⟩, ⟨59, true, (370217/1000000)⟩, ⟨167, true, (50269/500000)⟩, ⟨349, true, (3293/10000)⟩, ⟨347, true, (1433/10000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 18, 19, 25, 27, 30, 35, 38, 39, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [34, 12, 18, 4, 11, 43, 29], ⟨279, true, (54901/250000)⟩⟩, ⟨.polynomial 15, [18, 34, 38, 10, 44, 40, 25], ⟨237, true, (113609/500000)⟩⟩, ⟨.polynomial 17, [10, 33, 13, 45, 50, 37, 27], ⟨57, true, (126237/1000000)⟩⟩, ⟨.polynomial 19, [9, 49, 4], ⟨14, true, (444221/1000000)⟩⟩, ⟨.polynomial 20, [51, 50, 4], ⟨15, true, (65713/200000)⟩⟩, ⟨.polynomial 21, [52, 50, 8], ⟨59, true, (37023/100000)⟩⟩, ⟨.polynomial 22, [4, 49, 43], ⟨235, true, (206609/500000)⟩⟩, ⟨.polynomial 49, [11, 50, 42], ⟨245, true, (18607/50000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (18607/50000)⟩, ⟨235, true, (206609/500000)⟩, ⟨59, true, (37023/100000)⟩, ⟨15, true, (65713/200000)⟩, ⟨14, true, (444221/1000000)⟩, ⟨57, true, (126237/1000000)⟩, ⟨237, true, (113609/500000)⟩, ⟨279, true, (54901/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [23, 50, 9], ⟨124, true, (126131/250000)⟩⟩, ⟨.polynomial 24, [13, 8, 41], ⟨249, true, (62343/125000)⟩⟩, ⟨.polynomial 27, [43, 42, 12], ⟨149, true, (174161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [41, 47, 57, 18, 16, 32, 44], ⟨467, true, (117931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 48, 58, 19, 23, 32, 1], ⟨469, true, (391141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [41, 0, 58, 19, 41], ⟨46, false, (177051/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [41, 14, 60, 61, 64, 7, 24], ⟨236, true, (35377/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [42, 15, 61, 62, 23, 7, 6], ⟨246, true, (252621/1000000)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (252621/1000000)⟩, ⟨236, true, (35377/200000)⟩, ⟨46, false, (177051/500000)⟩, ⟨469, true, (391141/1000000)⟩, ⟨467, true, (117931/1000000)⟩, ⟨149, true, (174161/500000)⟩, ⟨249, true, (62343/125000)⟩, ⟨124, true, (126131/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,4, false⟩, [38, 29, 61, 30, 21, 27], ⟨46, true, (192311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [43, 52, 60, 21, 66, 0, 64], ⟨67, true, (21277/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [44, 53, 61, 22, 66, 29, 12], ⟨79, true, (182277/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [42, 21, 51, 52, 15, 30], ⟨47, true, (218081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [43, 22, 52, 53, 11, 10], ⟨247, true, (93073/500000)⟩⟩, ⟨.polynomial 30, [3, 9], ⟨49, true, (365583/500000)⟩⟩, ⟨.polynomial 32, [50, 3, 54], ⟨47, false, (380689/1000000)⟩⟩, ⟨.polynomial 34, [69, 5, 42], ⟨17, true, (299923/1000000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (299923/1000000)⟩, ⟨47, false, (380689/1000000)⟩, ⟨49, true, (365583/500000)⟩, ⟨247, true, (93073/500000)⟩, ⟨47, true, (218081/1000000)⟩, ⟨79, true, (182277/500000)⟩, ⟨67, true, (21277/200000)⟩, ⟨46, true, (192311/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨17, true, (299923/1000000)⟩, ⟨47, false, (380689/1000000)⟩, ⟨49, true, (365583/500000)⟩, ⟨247, true, (93073/500000)⟩, ⟨47, true, (218081/1000000)⟩, ⟨79, true, (182277/500000)⟩, ⟨67, true, (21277/200000)⟩, ⟨246, true, (252621/1000000)⟩, ⟨236, true, (35377/200000)⟩, ⟨46, false, (177051/500000)⟩, ⟨469, true, (391141/1000000)⟩, ⟨467, true, (117931/1000000)⟩, ⟨149, true, (174161/500000)⟩, ⟨235, true, (206609/500000)⟩, ⟨15, true, (65713/200000)⟩, ⟨57, true, (126237/1000000)⟩, ⟨279, true, (54901/250000)⟩, ⟨146, true, (158911/1000000)⟩, ⟨567, true, (9941/100000)⟩, ⟨79, false, (127483/250000)⟩, ⟨149, false, (250619185959/500000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 19, 21, 23, 25, 40, 46, 47, 48, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 36, [8, 35, 29], ⟨123, true, (72577/200000)⟩⟩, ⟨.polynomial 51, [8, 36, 18], ⟨124, true, (126133/250000)⟩⟩, ⟨.polynomial 37, [5, 18, 27], ⟨249, true, (399/800)⟩⟩, ⟨.polynomial 52, [31, 14, 21], ⟨456, true, (310341/1000000)⟩⟩, ⟨.polynomial 41, [8, 42, 6, 10, 23], ⟨46, true, (192313/1000000)⟩⟩, ⟨.polynomial 5, [3, 30, 2, 31, 25], ⟨247, true, (186149/1000000)⟩⟩, ⟨.polynomial 54, [46, 16, 44, 2, 15], ⟨569, true, (92117/500000)⟩⟩, ⟨.polynomial 42, [7, 32, 12, 33, 8], ⟨179, true, (162327/1000000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (162327/1000000)⟩, ⟨569, true, (92117/500000)⟩, ⟨247, true, (186149/1000000)⟩, ⟨46, true, (192313/1000000)⟩, ⟨456, true, (310341/1000000)⟩, ⟨249, true, (399/800)⟩, ⟨124, true, (126133/250000)⟩, ⟨123, true, (72577/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 15, [21, 34, 38, 6, 44, 40, 29], ⟨237, true, (227221/1000000)⟩⟩, ⟨.polynomial 55, [23, 34, 9, 36, 24, 21, 32], ⟨157, true, (15273/125000)⟩⟩, ⟨.polynomial 19, [5, 49, 27], ⟨14, true, (6941/15625)⟩⟩, ⟨.polynomial 21, [51, 49, 4], ⟨59, true, (185117/500000)⟩⟩, ⟨.polynomial 22, [3, 48, 42], ⟨235, true, (413221/1000000)⟩⟩, ⟨.polynomial 59, [41, 39, 3], ⟨145, true, (38523/125000)⟩⟩, ⟨.polynomial 27, [40, 39, 6], ⟨149, true, (348327/1000000)⟩⟩, ⟨.polynomial 60, [1], ⟨134, false, (86477/125000)⟩⟩]
def state63 : List Endpoint := [⟨134, false, (86477/125000)⟩, ⟨149, true, (348327/1000000)⟩, ⟨145, true, (38523/125000)⟩, ⟨235, true, (413221/1000000)⟩, ⟨59, true, (185117/500000)⟩, ⟨14, true, (6941/15625)⟩, ⟨157, true, (15273/125000)⟩, ⟨237, true, (227221/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [38, 44, 52, 10, 57, 18, 4], ⟨79, true, (364557/1000000)⟩⟩]
def state64 : List Endpoint := [⟨79, true, (364557/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-365583/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-6941/15625),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-185117/500000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-413221/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-72577/200000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((86477/125000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((86477/125000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-348327/1000000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-192313/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-364557/1000000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor31 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-117931/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (365583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((365583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (6941/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((6941/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (185117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((185117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (413221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((413221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (72577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((72577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (86477/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((86477/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (38523/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((38523/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (348327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((348327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (192313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((192313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (364557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((364557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨467, true, (117931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((117931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((18903/125000),(198311/1000000)), ((114311/500000),(374643/1000000)), ((188377/250000),(209929/250000)), ((264259/500000),(731443/1000000)), ((188377/250000),(209929/250000)), ((167503/250000),(149881/200000)), ((39331/200000),(233673/1000000)), ((457803/1000000),(495067/1000000)), ((553889/1000000),(150289/200000)), ((12151/20000),(96679/125000)), ((860251/1000000),1), ((18903/125000),(354149/1000000)), ((49791/250000),(18079/50000)), ((469353/500000),1)]

def box0 : Box := [((124453/1000000),(771/3125)), ((123831/1000000),(482197/1000000)), ((1061/2000),(8711/10000)), ((42457/100000),(84593/100000)), ((547201/1000000),(8711/10000)), ((568677/1000000),(437731/500000)), ((123829/1000000),(48651/125000)), ((355647/1000000),(322139/500000)), ((13577/31250),(220/251)), ((33453/62500),(220/251)), ((141877/200000),1), ((124453/1000000),(31657/55000)), ((124341/1000000),(5603/12500)), ((178587/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124453/1000000)⟩, ⟨1,0,false,(771/3125)⟩, ⟨1,12,false,(481083/1000000)⟩, ⟨1,13,true,(178587/200000)⟩, ⟨2,5,true,(568677/1000000)⟩, ⟨3,4,true,(547201/1000000)⟩, ⟨3,12,false,(5603/12500)⟩, ⟨4,11,true,(124453/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124453/1000000),(771/3125)), ((123831/1000000),(228297/500000)), ((538337/1000000),(8711/10000)), ((42457/100000),(49607/62500)), ((547201/1000000),(8711/10000)), ((568677/1000000),(437731/500000)), ((123829/1000000),(48651/125000)), ((355647/1000000),(322139/500000)), ((13577/31250),(220/251)), ((33453/62500),(220/251)), ((358097/500000),1), ((124453/1000000),(31657/55000)), ((1443/10000),(5603/12500)), ((178587/200000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(457879/1000000)⟩, ⟨5,2,true,(134263/250000)⟩, ⟨6,1,false,(228297/500000)⟩, ⟨6,2,true,(538337/1000000)⟩, ⟨7,12,true,(1443/10000)⟩, ⟨8,10,true,(358097/500000)⟩, ⟨9,3,false,(797417/1000000)⟩, ⟨10,3,false,(49607/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124453/1000000),(771/3125)), ((123831/1000000),(228297/500000)), ((538337/1000000),(8711/10000)), ((42457/100000),(49607/62500)), ((547201/1000000),(8711/10000)), ((568677/1000000),(104521/125000)), ((144377/1000000),(48651/125000)), ((177991/500000),(603977/1000000)), ((443489/1000000),(220/251)), ((66921/125000),(872837/1000000)), ((358097/500000),1), ((124453/1000000),(31657/55000)), ((1443/10000),(5603/12500)), ((178587/200000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(104521/125000)⟩, ⟨12,6,true,(13067/100000)⟩, ⟨13,7,false,(603977/1000000)⟩, ⟨14,7,true,(177991/500000)⟩, ⟨15,9,false,(872837/1000000)⟩, ⟨16,9,true,(66921/125000)⟩, ⟨17,6,true,(144377/1000000)⟩, ⟨18,8,true,(443489/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124453/1000000),(771/3125)), ((123831/1000000),(228297/500000)), ((547201/1000000),(861041/1000000)), ((42457/100000),(49607/62500)), ((547201/1000000),(861041/1000000)), ((568677/1000000),(104521/125000)), ((144377/1000000),(360621/1000000)), ((47041/125000),(603977/1000000)), ((484099/1000000),(7781/10000)), ((66921/125000),(209101/250000)), ((358097/500000),1), ((124453/1000000),(31657/55000)), ((1443/10000),(5603/12500)), ((178587/200000),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(360621/1000000)⟩, ⟨20,8,false,(7781/10000)⟩, ⟨21,9,false,(209101/250000)⟩, ⟨22,8,true,(484099/1000000)⟩, ⟨23,7,true,(47041/125000)⟩, ⟨24,2,true,(547201/1000000)⟩, ⟨25,2,false,(861041/1000000)⟩, ⟨26,4,false,(861041/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31833/250000),(30251/125000)), ((223569/1000000),(228297/500000)), ((278211/500000),(861041/1000000)), ((85583/200000),(49607/62500)), ((547201/1000000),(861041/1000000)), ((588537/1000000),(104521/125000)), ((144377/1000000),(360621/1000000)), ((47041/125000),(603977/1000000)), ((484099/1000000),(7781/10000)), ((66921/125000),(209101/250000)), ((358097/500000),1), ((124453/1000000),(31657/55000)), ((1443/10000),(5603/12500)), ((56367/62500),1)]
def cutGroup4 : List Cut := [⟨27,1,true,(13067/100000)⟩, ⟨28,5,true,(588537/1000000)⟩, ⟨29,3,true,(85583/200000)⟩, ⟨30,2,true,(278211/500000)⟩, ⟨0,0,true,(31833/250000)⟩, ⟨31,1,true,(223569/1000000)⟩, ⟨1,0,false,(30251/125000)⟩, ⟨1,13,true,(56367/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31833/250000),(30251/125000)), ((223569/1000000),(26691/62500)), ((328777/500000),(861041/1000000)), ((85583/200000),(49607/62500)), ((113711/200000),(861041/1000000)), ((588537/1000000),(104521/125000)), ((144377/1000000),(360621/1000000)), ((47041/125000),(603977/1000000)), ((484099/1000000),(7781/10000)), ((66921/125000),(209101/250000)), ((358097/500000),1), ((4559/31250),(31657/55000)), ((175489/1000000),(218393/500000)), ((56367/62500),1)]
def cutGroup5 : List Cut := [⟨3,4,true,(113711/200000)⟩, ⟨3,12,false,(218393/500000)⟩, ⟨4,11,true,(4559/31250)⟩, ⟨5,1,false,(22391/50000)⟩, ⟨5,2,true,(63679/100000)⟩, ⟨6,1,false,(26691/62500)⟩, ⟨6,2,true,(328777/500000)⟩, ⟨7,12,true,(175489/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31833/250000),(30251/125000)), ((223569/1000000),(26691/62500)), ((328777/500000),(856443/1000000)), ((85583/200000),(745603/1000000)), ((113711/200000),(861041/1000000)), ((588537/1000000),(825203/1000000)), ((144377/1000000),(353169/1000000)), ((47041/125000),(18047/31250)), ((484099/1000000),(7781/10000)), ((556557/1000000),(209101/250000)), ((209417/250000),1), ((4559/31250),(522137/1000000)), ((175489/1000000),(218393/500000)), ((56367/62500),1)]
def cutGroup6 : List Cut := [⟨8,2,false,(856443/1000000)⟩, ⟨8,10,true,(209417/250000)⟩, ⟨8,11,false,(522137/1000000)⟩, ⟨9,3,false,(745603/1000000)⟩, ⟨11,5,false,(825203/1000000)⟩, ⟨13,6,false,(353169/1000000)⟩, ⟨13,7,false,(18047/31250)⟩, ⟨16,9,true,(556557/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31833/250000),(30251/125000)), ((223569/1000000),(26691/62500)), ((328777/500000),(856443/1000000)), ((85583/200000),(745603/1000000)), ((113711/200000),(861041/1000000)), ((588537/1000000),(825203/1000000)), ((16221/100000),(67521/200000)), ((399741/1000000),(18047/31250)), ((508573/1000000),(767289/1000000)), ((556557/1000000),(802451/1000000)), ((209417/250000),1), ((4559/31250),(522137/1000000)), ((175489/1000000),(218393/500000)), ((56367/62500),1)]
def cutGroup7 : List Cut := [⟨17,6,true,(15379/100000)⟩, ⟨18,8,true,(508573/1000000)⟩, ⟨32,6,true,(16221/100000)⟩, ⟨19,6,false,(84919/250000)⟩, ⟨20,8,false,(767289/1000000)⟩, ⟨21,9,false,(802451/1000000)⟩, ⟨23,6,false,(67521/200000)⟩, ⟨23,7,true,(399741/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((36737/250000),(30251/125000)), ((223569/1000000),(26691/62500)), ((328777/500000),(211163/250000)), ((95823/200000),(745603/1000000)), ((113711/200000),(211163/250000)), ((12239/20000),(825203/1000000)), ((16221/100000),(67521/200000)), ((399741/1000000),(18047/31250)), ((508573/1000000),(767289/1000000)), ((556557/1000000),(802451/1000000)), ((209417/250000),1), ((36737/250000),(118507/250000)), ((175489/1000000),(218393/500000)), ((56367/62500),1)]
def cutGroup8 : List Cut := [⟨24,4,false,(856443/1000000)⟩, ⟨33,3,true,(95823/200000)⟩, ⟨34,0,true,(36737/250000)⟩, ⟨35,11,true,(36737/250000)⟩, ⟨25,2,false,(211163/250000)⟩, ⟨25,11,false,(118507/250000)⟩, ⟨26,4,false,(211163/250000)⟩, ⟨28,5,true,(12239/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((74869/500000),(112039/500000)), ((114311/500000),(4049/10000)), ((328777/500000),(211163/250000)), ((95823/200000),(745603/1000000)), ((152731/250000),(211163/250000)), ((12239/20000),(825203/1000000)), ((16221/100000),(67521/200000)), ((399741/1000000),(18047/31250)), ((508573/1000000),(767289/1000000)), ((556557/1000000),(802451/1000000)), ((209417/250000),1), ((75483/500000),(118507/250000)), ((175489/1000000),(18079/50000)), ((469353/500000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(74869/500000)⟩, ⟨31,1,true,(114311/500000)⟩, ⟨1,0,false,(112039/500000)⟩, ⟨1,12,false,(18079/50000)⟩, ⟨1,13,true,(469353/500000)⟩, ⟨3,4,true,(152731/250000)⟩, ⟨4,11,true,(75483/500000)⟩, ⟨6,1,false,(4049/10000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((74869/500000),(112039/500000)), ((114311/500000),(4049/10000)), ((334187/500000),(843603/1000000)), ((95823/200000),(731443/1000000)), ((152731/250000),(211163/250000)), ((631387/1000000),(149881/200000)), ((16221/100000),(67521/200000)), ((399741/1000000),(18047/31250)), ((508573/1000000),(767289/1000000)), ((556557/1000000),(802451/1000000)), ((860251/1000000),1), ((75483/500000),(465167/1000000)), ((49791/250000),(18079/50000)), ((469353/500000),1)]
def cutGroup10 : List Cut := [⟨6,2,true,(334187/500000)⟩, ⟨7,12,true,(49791/250000)⟩, ⟨8,2,false,(843603/1000000)⟩, ⟨8,10,true,(860251/1000000)⟩, ⟨8,11,false,(465167/1000000)⟩, ⟨9,3,false,(731443/1000000)⟩, ⟨11,5,false,(149881/200000)⟩, ⟨13,5,true,(631387/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((74869/500000),(112039/500000)), ((114311/500000),(4049/10000)), ((334187/500000),(843603/1000000)), ((95823/200000),(731443/1000000)), ((152731/250000),(211163/250000)), ((631387/1000000),(149881/200000)), ((39331/200000),(134759/500000)), ((399741/1000000),(495067/1000000)), ((553889/1000000),(150289/200000)), ((12151/20000),(802451/1000000)), ((860251/1000000),1), ((75483/500000),(465167/1000000)), ((49791/250000),(18079/50000)), ((469353/500000),1)]
def cutGroup11 : List Cut := [⟨13,6,false,(134759/500000)⟩, ⟨13,7,false,(495067/1000000)⟩, ⟨36,9,true,(14333/25000)⟩, ⟨16,9,true,(12151/20000)⟩, ⟨17,6,true,(82473/500000)⟩, ⟨18,8,true,(553889/1000000)⟩, ⟨32,6,true,(39331/200000)⟩, ⟨20,8,false,(150289/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((74869/500000),(198311/1000000)), ((114311/500000),(4049/10000)), ((188377/250000),(843603/1000000)), ((482253/1000000),(731443/1000000)), ((188377/250000),(843603/1000000)), ((631387/1000000),(149881/200000)), ((39331/200000),(233673/1000000)), ((457803/1000000),(495067/1000000)), ((553889/1000000),(150289/200000)), ((12151/20000),(96679/125000)), ((860251/1000000),1), ((75483/500000),(465167/1000000)), ((49791/250000),(18079/50000)), ((469353/500000),1)]
def cutGroup12 : List Cut := [⟨21,9,false,(96679/125000)⟩, ⟨23,0,false,(198311/1000000)⟩, ⟨23,4,true,(188377/250000)⟩, ⟨23,6,false,(233673/1000000)⟩, ⟨23,7,true,(457803/1000000)⟩, ⟨24,2,true,(188377/250000)⟩, ⟨24,4,false,(843603/1000000)⟩, ⟨33,3,true,(482253/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨34,0,true,(18903/125000)⟩, ⟨34,1,false,(374643/1000000)⟩, ⟨35,11,true,(18903/125000)⟩, ⟨25,2,false,(209929/250000)⟩, ⟨25,3,true,(264259/500000)⟩, ⟨25,11,false,(354149/1000000)⟩, ⟨26,4,false,(209929/250000)⟩, ⟨28,5,true,(167503/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-418207141891/1000000000000))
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
            [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((-8196224239/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((6543790383/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-93406559759/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-234944573079/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8085775799/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-349444643941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-86235480311/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-117621692729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-173855662801/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-30453855813/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-80793544451/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-88097860663/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-103967/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-106767406231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-70940836269/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-309738398921/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-97408504451/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25516938637/1000000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-29269862871/1000000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-9634118823/125000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-53221751851/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (6,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨169, false, (32798947319/200000000000)⟩, ⟨156, false, (303420150467/1000000000000)⟩, ⟨469, false, (43539382503/100000000000)⟩, ⟨149, false, (9528735013/25000000000)⟩, ⟨456, false, (39619338907/100000000000)⟩, ⟨145, false, (56100346963/125000000000)⟩, ⟨245, false, (123491575263/250000000000)⟩, ⟨123, false, (45795689907/100000000000)⟩, ⟨235, false, (305547/500000)⟩, ⟨16, false, (139778748813/1000000000000)⟩, ⟨59, false, (8495080693/15625000000)⟩, ⟨39, false, (11990786899/15625000000)⟩, ⟨13, false, (125575539149/250000000000)⟩, ⟨35, false, (209929/250000)⟩, ⟨569, true, (81882816521/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (48991/125000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (103967/200000)⟩, ⟨135, true, (188377/250000)⟩, ⟨346, true, (193793465803/500000000000)⟩, ⟨134, true, (68899653037/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (72537739829/125000000000)⟩, ⟨249, true, (148482599669/250000000000)⟩, ⟨246, true, (349444643941/1000000000000)⟩, ⟨124, true, (308501131679/500000000000)⟩, ⟨237, true, (920717723/4000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨45, true, (22125595593/62500000000)⟩, ⟨39, true, (37336872979/62500000000)⟩, ⟨36, true, (234528147641/1000000000000)⟩, ⟨35, true, (188377/250000)⟩, ⟨26, true, (98324429729/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (32798947319/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((32798947319/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (303420150467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((303420150467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (43539382503/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((43539382503/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (9528735013/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((9528735013/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (39619338907/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((39619338907/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (56100346963/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56100346963/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (123491575263/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((123491575263/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (45795689907/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((45795689907/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (305547/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((305547/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (139778748813/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((139778748813/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (8495080693/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((8495080693/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (11990786899/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((11990786899/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (125575539149/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((125575539149/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (209929/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((209929/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (5,6,9) false (81882816521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-81882816521/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (48991/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-48991/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (103967/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-103967/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (188377/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-188377/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (193793465803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-193793465803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (68899653037/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-68899653037/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (72537739829/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-72537739829/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (148482599669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-148482599669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (349444643941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-349444643941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (308501131679/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-308501131679/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (920717723/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-920717723/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (22125595593/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-22125595593/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (37336872979/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-37336872979/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (234528147641/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-234528147641/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (188377/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-188377/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (98324429729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-98324429729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [[(-1,[45, 69]), (1,[46, 59]), (-1,[49, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (1,[35, 256]), (-1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(1,[235, 567]), (-1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(1,[124, 169]), (-1,[126, 149]), (-1,[129, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(1,[145, 169]), (1,[146, 159]), (-1,[149, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,4,5,7,9⟩
def clause : Clause := [[(1,[145, 179]), (-1,[147, 159]), (-1,[149, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(-1,[26, 136]), (-1,[36, 126]), (1,[16, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (-1,[56, 126]), (1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (-1,[16, 567]), (1,[67, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(1,[456, 167]), (-1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (-1,[257, 479]), (1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(1,[247, 179]), (-1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [42, 34, 25], ⟨29, true, (71081/250000)⟩⟩, ⟨.polynomial 1, [13, 36, 19], ⟨36, false, (316303/1000000)⟩⟩, ⟨.polynomial 2, [38, 36, 16], ⟨59, true, (69953/200000)⟩⟩, ⟨.polynomial 3, [36, 31, 23], ⟨235, true, (416179/1000000)⟩⟩, ⟨.polynomial 4, [11, 31, 22], ⟨236, false, (271957/1000000)⟩⟩, ⟨.polynomial 5, [11, 33, 22], ⟨247, false, (307967/1000000)⟩⟩, ⟨.polynomial 6, [9, 22, 21], ⟨179, false, (3903/20000)⟩⟩, ⟨.polynomial 7, [50, 4, 6, 48, 18], ⟨25, true, (8039/25000)⟩⟩]
def state0 : List Endpoint := [⟨25, true, (8039/25000)⟩, ⟨179, false, (3903/20000)⟩, ⟨247, false, (307967/1000000)⟩, ⟨236, false, (271957/1000000)⟩, ⟨235, true, (416179/1000000)⟩, ⟨59, true, (69953/200000)⟩, ⟨36, false, (316303/1000000)⟩, ⟨29, true, (71081/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 42, 7, 44, 18], ⟨26, true, (103639/1000000)⟩⟩, ⟨.polynomial 9, [50, 43, 48, 45, 7], ⟨59, true, (397193/1000000)⟩⟩, ⟨.polynomial 10, [48, 44, 47, 46, 20], ⟨46, true, (179267/1000000)⟩⟩, ⟨.polynomial 11, [43, 26, 41, 27, 14], ⟨247, true, (147733/500000)⟩⟩, ⟨.polynomial 11, [44, 27, 42, 28, 6], ⟨149, true, (365677/1000000)⟩⟩, ⟨.polynomial 11, [7, 16, 43, 29, 28], ⟨124, false, (167059/250000)⟩⟩, ⟨.polynomial 11, [8, 17, 46, 29, 44], ⟨147, false, (101023/1000000)⟩⟩, ⟨.polynomial 12, [7, 36, 51, 11, 28], ⟨256, true, (245157/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (245157/1000000)⟩, ⟨147, false, (101023/1000000)⟩, ⟨124, false, (167059/250000)⟩, ⟨149, true, (365677/1000000)⟩, ⟨247, true, (147733/500000)⟩, ⟨46, true, (179267/1000000)⟩, ⟨59, true, (397193/1000000)⟩, ⟨26, true, (103639/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [8, 36, 57, 44, 24], ⟨57, true, (16361/100000)⟩⟩, ⟨.polynomial 14, [0, 36, 7, 37, 30], ⟨579, true, (3761/31250)⟩⟩, ⟨.polynomial 15, [47, 38, 46, 40, 26], ⟨157, true, (202987/1000000)⟩⟩, ⟨.polynomial 16, [3, 39, 47, 40, 27], ⟨567, true, (116421/1000000)⟩⟩, ⟨.polynomial 17, [52, 38, 47, 44, 27], ⟨146, true, (237233/1000000)⟩⟩, ⟨.polynomial 18, [50, 39, 48, 43, 28], ⟨156, true, (16929/62500)⟩⟩, ⟨.polynomial 19, [54, 3, 51, 38, 27], ⟨127, true, (39931/100000)⟩⟩, ⟨.polynomial 20, [50, 10, 49, 2, 9], ⟨169, true, (7497/50000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (7497/50000)⟩, ⟨127, true, (39931/100000)⟩, ⟨156, true, (16929/62500)⟩, ⟨146, true, (237233/1000000)⟩, ⟨567, true, (116421/1000000)⟩, ⟨157, true, (202987/1000000)⟩, ⟨579, true, (3761/31250)⟩, ⟨57, true, (16361/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨169, true, (7497/50000)⟩, ⟨127, true, (39931/100000)⟩, ⟨156, true, (16929/62500)⟩, ⟨146, true, (237233/1000000)⟩, ⟨567, true, (116421/1000000)⟩, ⟨157, true, (202987/1000000)⟩, ⟨579, true, (3761/31250)⟩, ⟨147, false, (101023/1000000)⟩, ⟨124, false, (167059/250000)⟩, ⟨149, true, (365677/1000000)⟩, ⟨247, true, (147733/500000)⟩, ⟨46, true, (179267/1000000)⟩, ⟨26, true, (103639/1000000)⟩, ⟨179, false, (3903/20000)⟩, ⟨247, false, (307967/1000000)⟩, ⟨236, false, (271957/1000000)⟩, ⟨169, false, (32798947319/200000000000)⟩, ⟨156, false, (303420150467/1000000000000)⟩, ⟨469, false, (43539382503/100000000000)⟩, ⟨456, false, (39619338907/100000000000)⟩, ⟨145, false, (56100346963/125000000000)⟩, ⟨16, false, (139778748813/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨356, true, (103967/200000)⟩, ⟨346, true, (193793465803/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (349444643941/1000000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨36, true, (234528147641/1000000000000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 17, 18, 19, 24, 25, 26, 28, 29, 33, 39, 40, 42, 45, 47, 49, 50, 51, 52, 55, 58, 60, 64] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [8, 16, 29, 9, 28], ⟨146, false, (135447/500000)⟩⟩, ⟨.polynomial 21, [4, 6, 24, 3, 21], ⟨167, true, (5107/31250)⟩⟩, ⟨.polynomial 22, [11, 4, 22, 18, 1], ⟨159, true, (46969/500000)⟩⟩, ⟨.polynomial 23, [23, 16, 26, 0, 12], ⟨157, false, (215621/1000000)⟩⟩, ⟨.polynomial 24, [3, 17, 11, 20, 13], ⟨167, false, (94937/500000)⟩⟩, ⟨.polynomial 25, [17, 29, 39, 34, 20], ⟨16, true, (115641/1000000)⟩⟩, ⟨.polynomial 26, [17, 33, 38, 37, 24], ⟨26, true, (28233/250000)⟩⟩, ⟨.polynomial 27, [0, 9, 40, 36, 28], ⟨256, true, (70179/250000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (70179/250000)⟩, ⟨26, true, (28233/250000)⟩, ⟨16, true, (115641/1000000)⟩, ⟨167, false, (94937/500000)⟩, ⟨157, false, (215621/1000000)⟩, ⟨159, true, (46969/500000)⟩, ⟨167, true, (5107/31250)⟩, ⟨146, false, (135447/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [41, 6, 2, 12, 25], ⟨67, true, (94461/1000000)⟩⟩, ⟨.polynomial 29, [0, 9, 41, 7, 30], ⟨679, true, (210059/1000000)⟩⟩, ⟨.polynomial 30, [41, 34, 39, 36, 25], ⟨146, true, (252039/1000000)⟩⟩, ⟨.polynomial 31, [3, 35, 40, 36, 26], ⟨156, true, (273761/1000000)⟩⟩, ⟨.polynomial 32, [41, 2, 39, 10, 28], ⟨267, true, (105899/500000)⟩⟩, ⟨.polynomial 33, [32, 8, 2, 17, 1], ⟨467, false, (167607/1000000)⟩⟩, ⟨.polynomial 34, [28, 10, 44, 37, 15], ⟨457, false, (72319/500000)⟩⟩, ⟨.polynomial 35, [25, 21, 45, 37, 0], ⟨279, true, (76413/250000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (76413/250000)⟩, ⟨457, false, (72319/500000)⟩, ⟨467, false, (167607/1000000)⟩, ⟨267, true, (105899/500000)⟩, ⟨156, true, (273761/1000000)⟩, ⟨146, true, (252039/1000000)⟩, ⟨679, true, (210059/1000000)⟩, ⟨67, true, (94461/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (76413/250000)⟩, ⟨467, false, (167607/1000000)⟩, ⟨267, true, (105899/500000)⟩, ⟨167, true, (5107/31250)⟩, ⟨247, true, (147733/500000)⟩, ⟨179, false, (3903/20000)⟩, ⟨247, false, (307967/1000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 14, 26, 29, 30, 38, 39] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [4, 3, 2, 8, 1], ⟨127, true, (101403/250000)⟩⟩, ⟨.polynomial 37, [0, 8, 1, 9, 6], ⟨247, true, (338957/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (338957/1000000)⟩, ⟨127, true, (101403/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  exact false_of_endpoints (index := areaIndex (2,4,7))
    (l := 0) (u := 8) (low := (338957/1000000)) (high := (307967/1000000))
    hstate5 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hAPS hBFQ hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmppm
