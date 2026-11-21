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

/-! The scalar contradiction of the HA/EF route Rmpmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmmp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,3,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (746759/1000000)⟩, ⟨358, false, (939/2000)⟩, ⟨135, false, (8711/10000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327102806639/500000000000)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (170960175171/500000000000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (46370387517/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((46370387517/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (53653442703/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((53653442703/100000000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (746759/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((746759/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (939/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((939/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (8711/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((8711/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (939/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((939/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (87610553509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((87610553509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (746759/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((746759/1000000))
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
    cap_seed hs (0,4,1) true (751023/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((751023/1000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1061/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1061/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2215197827/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2215197827/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,4) true (161604521861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-161604521861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (1,[45, 356]), (-1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (-1,[249, 56]), (1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 1 0 4 5 9
def clause : Clause := [[(-1,[45, 129]), (-1,[459, 12]), (-1,[59, 124]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 7 0 3 4 9
def clause : Clause := [[(-1,[34, 579]), (1,[349, 57]), (-1,[49, 357]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,2,4,5,9⟩
def clause : Clause := [[(-1,[24, 59]), (1,[25, 49]), (-1,[29, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 1 6 0 4 5 9
def clause : Clause := [[(-1,[45, 169]), (-1,[459, 16]), (-1,[59, 146]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (1,[45, 379]), (-1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,3,5,9⟩
def clause : Clause := [[(-1,[34, 459]), (1,[45, 349]), (-1,[49, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(-1,[237, 69]), (-1,[379, 26]), (1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 9 2 3 5 1
def clause : Clause := [[(-1,[235, 149]), (1,[135, 249]), (-1,[125, 349]), (-1,[123, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(-1,[14, 478]), (1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 6 2 3 4 9
def clause : Clause := [[(-1,[234, 169]), (-1,[349, 126]), (-1,[249, 136]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (-1,[37, 139]), (1,[39, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(1,[45, 157]), (-1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (-1,[125, 357]), (1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 3 2 4 5 9
def clause : Clause := [[(-1,[245, 39]), (-1,[459, 23]), (-1,[259, 34]), (1,[249, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(-1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 9 0 3 4 5
def clause : Clause := [[(-1,[34, 259]), (-1,[345, 29]), (-1,[45, 239]), (1,[35, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (-1,[269, 347]), (1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 7 4 5 6 9
def clause : Clause := [[(1,[456, 379]), (-1,[569, 347]), (-1,[469, 357]), (-1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 5 0 3 6 9
def clause : Clause := [[(-1,[36, 459]), (-1,[369, 45]), (-1,[69, 345]), (1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(-1,[25, 479]), (1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 7 0 3 6 9
def clause : Clause := [[(-1,[36, 479]), (-1,[369, 47]), (-1,[69, 347]), (1,[39, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [[(-1,[235, 467]), (1,[356, 247]), (-1,[256, 347]), (-1,[236, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(1,[356, 479]), (1,[567, 349]), (-1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 5 1 0 3 6 9
def clause : Clause := [[(1,[36, 159]), (-1,[369, 15]), (-1,[69, 135]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 5 6 2 3 1 9
def clause : Clause := [[(-1,[123, 569]), (1,[139, 256]), (-1,[129, 356]), (1,[239, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (1,[137, 456]), (-1,[347, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 34, 30], ⟨347, false, (567/2000)⟩⟩, ⟨.polynomial 1, [58, 49, 54, 52, 21], ⟨25, true, (211443/1000000)⟩⟩, ⟨.polynomial 2, [47, 38, 46, 39, 5], ⟨234, true, (48659/500000)⟩⟩, ⟨.polynomial 3, [41, 31, 40, 33, 5], ⟨347, true, (30141/250000)⟩⟩, ⟨.polynomial 4, [42, 31, 41, 33, 6], ⟨349, true, (6713/25000)⟩⟩, ⟨.polynomial 5, [56, 36, 54, 43, 24], ⟨356, true, (25211/100000)⟩⟩, ⟨.polynomial 6, [57, 36, 56, 40, 13], ⟨57, true, (40087/250000)⟩⟩, ⟨.polynomial 7, [58, 36, 55, 45, 11], ⟨45, true, (7561/25000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (7561/25000)⟩, ⟨57, true, (40087/250000)⟩, ⟨356, true, (25211/100000)⟩, ⟨349, true, (6713/25000)⟩, ⟨347, true, (30141/250000)⟩, ⟨234, true, (48659/500000)⟩, ⟨25, true, (211443/1000000)⟩, ⟨347, false, (567/2000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [59, 37, 56, 46, 27], ⟨359, true, (327319/1000000)⟩⟩, ⟨.polynomial 8, [44, 39, 43, 41, 16], ⟨157, true, (40087/250000)⟩⟩, ⟨.polynomial 9, [44, 39, 1, 40, 17], ⟨579, true, (120101/1000000)⟩⟩, ⟨.polynomial 10, [54, 44, 52, 48, 25], ⟨146, true, (33471/250000)⟩⟩, ⟨.polynomial 11, [57, 36, 52, 47, 22], ⟨139, true, (105727/500000)⟩⟩, ⟨.polynomial 12, [56, 37, 53, 45, 23], ⟨149, true, (37751/250000)⟩⟩, ⟨.polynomial 13, [59, 63, 47, 12, 55, 65, 30], ⟨236, true, (36283/250000)⟩⟩, ⟨.polynomial 14, [48, 63, 38, 66, 2, 64, 31], ⟨369, true, (145133/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (145133/1000000)⟩, ⟨236, true, (36283/250000)⟩, ⟨149, true, (37751/250000)⟩, ⟨139, true, (105727/500000)⟩, ⟨146, true, (33471/250000)⟩, ⟨579, true, (120101/1000000)⟩, ⟨157, true, (40087/250000)⟩, ⟨359, true, (327319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 57, 10, 71, 65, 61, 26], ⟨36, true, (120011/1000000)⟩⟩, ⟨.polynomial 16, [68, 57, 8, 72, 65, 62, 27], ⟨39, true, (311537/1000000)⟩⟩, ⟨.polynomial 17, [10, 59, 49, 73, 67, 61, 28], ⟨46, true, (122113/1000000)⟩⟩, ⟨.polynomial 18, [68, 6, 65, 54, 67, 52, 40], ⟨569, true, (145133/1000000)⟩⟩, ⟨.polynomial 19, [51, 7, 0, 57, 49, 53, 26], ⟨469, true, (85663/500000)⟩⟩, ⟨.polynomial 20, [72, 46, 69, 17, 3, 51, 25], ⟨47, true, (14991/100000)⟩⟩, ⟨.polynomial 21, [57, 47, 46, 18, 9, 52, 26], ⟨147, true, (13427/125000)⟩⟩, ⟨.polynomial 22, [79, 3, 65, 72, 76, 54, 40], ⟨256, true, (158777/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (158777/1000000)⟩, ⟨147, true, (13427/125000)⟩, ⟨47, true, (14991/100000)⟩, ⟨469, true, (85663/500000)⟩, ⟨569, true, (145133/1000000)⟩, ⟨46, true, (122113/1000000)⟩, ⟨39, true, (311537/1000000)⟩, ⟨36, true, (120011/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 47, 15, 71, 72, 57, 44], ⟨156, true, (128507/1000000)⟩⟩, ⟨.polynomial 24, [8, 71, 9], ⟨39, true, (5596/15625)⟩⟩, ⟨.polynomial 25, [4, 19, 56], ⟨45, true, (201629/500000)⟩⟩, ⟨.polynomial 26, [8, 73, 6], ⟨49, true, (386439/1000000)⟩⟩, ⟨.polynomial 27, [77, 75, 3], ⟨15, true, (314507/1000000)⟩⟩, ⟨.polynomial 28, [78, 75, 9], ⟨59, true, (331133/1000000)⟩⟩, ⟨.polynomial 29, [15, 71, 63], ⟨123, true, (82783/250000)⟩⟩, ⟨.polynomial 30, [7, 72, 6], ⟨125, true, (95071/250000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (95071/250000)⟩, ⟨123, true, (82783/250000)⟩, ⟨59, true, (331133/1000000)⟩, ⟨15, true, (314507/1000000)⟩, ⟨49, true, (386439/1000000)⟩, ⟨45, true, (201629/500000)⟩, ⟨39, true, (5596/15625)⟩, ⟨156, true, (128507/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [28, 66, 62], ⟨345, true, (76641/250000)⟩⟩, ⟨.polynomial 32, [63, 10, 23], ⟨145, true, (90191/250000)⟩⟩, ⟨.polynomial 33, [64, 59, 23], ⟨459, true, (306101/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (314507/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (159809/250000)⟩⟩, ⟨.polynomial 36, [4], ⟨135, false, (173359/250000)⟩⟩, ⟨.polynomial 37, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [60, 72, 86, 22, 12, 6, 5], ⟨456, true, (82563/250000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (82563/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (173359/250000)⟩, ⟨134, false, (159809/250000)⟩, ⟨13, true, (314507/1000000)⟩, ⟨459, true, (306101/1000000)⟩, ⟨145, true, (90191/250000)⟩, ⟨345, true, (76641/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [61, 73, 87, 23, 12, 35, 26], ⟨469, true, (201177/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [59, 29, 88, 22, 11, 6, 65], ⟨569, true, (2023/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [58, 17, 89, 91, 94, 9, 79], ⟨346, true, (309571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [58, 1, 89, 92, 94, 17], ⟨36, true, (126399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [58, 77, 85, 29, 12, 79], ⟨156, true, (64737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [52, 75, 79, 41, 97, 64], ⟨47, false, (180229/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [53, 76, 80, 42, 97, 19], ⟨57, true, (184961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [54, 77, 81, 43, 3, 28, 96], ⟨67, true, (52691/500000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (52691/500000)⟩, ⟨57, true, (184961/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨156, true, (64737/500000)⟩, ⟨36, true, (126399/1000000)⟩, ⟨346, true, (309571/1000000)⟩, ⟨569, true, (2023/12500)⟩, ⟨469, true, (201177/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨67, true, (52691/500000)⟩, ⟨57, true, (184961/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨156, true, (64737/500000)⟩, ⟨36, true, (126399/1000000)⟩, ⟨346, true, (309571/1000000)⟩, ⟨569, true, (2023/12500)⟩, ⟨469, true, (201177/1000000)⟩, ⟨456, true, (82563/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (173359/250000)⟩, ⟨134, false, (159809/250000)⟩, ⟨13, true, (314507/1000000)⟩, ⟨459, true, (306101/1000000)⟩, ⟨145, true, (90191/250000)⟩, ⟨345, true, (76641/250000)⟩, ⟨123, true, (82783/250000)⟩, ⟨59, true, (331133/1000000)⟩, ⟨49, true, (386439/1000000)⟩, ⟨45, true, (201629/500000)⟩, ⟨39, true, (5596/15625)⟩, ⟨147, true, (13427/125000)⟩, ⟨46, true, (122113/1000000)⟩, ⟨369, true, (145133/1000000)⟩, ⟨359, true, (327319/1000000)⟩, ⟨347, true, (30141/250000)⟩, ⟨234, true, (48659/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25, 29, 32, 39, 44, 45, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 78, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [33, 52, 54, 25, 55, 14], ⟨157, true, (5517/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [34, 53, 55, 26, 25, 14], ⟨579, true, (125469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [35, 54, 56, 27, 25, 9, 8], ⟨679, true, (40131/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [33, 2, 24, 55, 18, 60], ⟨347, true, (66551/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [32, 2, 54, 56, 71, 70, 24], ⟨37, true, (348103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [33, 3, 55, 57, 24, 23], ⟨47, true, (7919/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [34, 4, 56, 58, 50, 23], ⟨57, false, (346817/1000000)⟩⟩, ⟨.polynomial 38, [11, 70, 30], ⟨39, true, (91133/250000)⟩⟩]
def state6 : List Endpoint := [⟨39, true, (91133/250000)⟩, ⟨57, false, (346817/1000000)⟩, ⟨47, true, (7919/50000)⟩, ⟨37, true, (348103/1000000)⟩, ⟨347, true, (66551/500000)⟩, ⟨679, true, (40131/250000)⟩, ⟨579, true, (125469/1000000)⟩, ⟨157, true, (5517/31250)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [2, 9, 60], ⟨45, true, (436341/1000000)⟩⟩, ⟨.polynomial 40, [31, 72, 16], ⟨49, true, (41629/100000)⟩⟩, ⟨.polynomial 41, [75, 74, 13], ⟨15, true, (157737/500000)⟩⟩, ⟨.polynomial 42, [76, 74, 17], ⟨59, true, (1087/3125)⟩⟩, ⟨.polynomial 43, [12, 75, 9], ⟨79, true, (179453/500000)⟩⟩, ⟨.polynomial 0, [9, 67, 65], ⟨345, true, (159551/500000)⟩⟩, ⟨.polynomial 44, [66, 35, 13], ⟨145, true, (1178/3125)⟩⟩, ⟨.polynomial 45, [67, 65, 13], ⟨459, true, (311469/1000000)⟩⟩]
def state7 : List Endpoint := [⟨459, true, (311469/1000000)⟩, ⟨145, true, (1178/3125)⟩, ⟨345, true, (159551/500000)⟩, ⟨79, true, (179453/500000)⟩, ⟨59, true, (1087/3125)⟩, ⟨15, true, (157737/500000)⟩, ⟨49, true, (41629/100000)⟩, ⟨45, true, (436341/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [88, 4, 84, 82, 61], ⟨25, true, (8769/40000)⟩⟩, ⟨.polynomial 46, [83, 80, 9, 82, 57], ⟨36, true, (127307/1000000)⟩⟩, ⟨.polynomial 47, [44, 73, 34, 4, 29], ⟨235, true, (123031/500000)⟩⟩, ⟨.polynomial 48, [0, 75, 81, 5, 51], ⟨234, true, (111949/1000000)⟩⟩, ⟨.polynomial 49, [6, 73, 25, 75, 31], ⟨356, true, (37917/125000)⟩⟩, ⟨.polynomial 50, [12, 71, 11, 73, 49], ⟨47, true, (85501/500000)⟩⟩, ⟨.polynomial 6, [88, 74, 13, 76, 55], ⟨57, true, (95757/500000)⟩⟩, ⟨.polynomial 7, [89, 7, 11, 9, 67], ⟨359, true, (200167/500000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (200167/500000)⟩, ⟨57, true, (95757/500000)⟩, ⟨47, true, (85501/500000)⟩, ⟨356, true, (37917/125000)⟩, ⟨234, true, (111949/1000000)⟩, ⟨235, true, (123031/500000)⟩, ⟨36, true, (127307/1000000)⟩, ⟨25, true, (8769/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [79, 76, 78, 9, 57], ⟨157, true, (22469/125000)⟩⟩, ⟨.polynomial 11, [41, 74, 84, 80, 61], ⟨139, true, (217347/1000000)⟩⟩, ⟨.polynomial 12, [87, 75, 85, 11, 62], ⟨149, true, (92113/500000)⟩⟩, ⟨.polynomial 51, [22, 79, 5, 81, 20], ⟨347, true, (139199/1000000)⟩⟩, ⟨.polynomial 52, [5, 78, 15, 80, 30], ⟨579, true, (142011/1000000)⟩⟩, ⟨.polynomial 13, [45, 94, 82, 12, 89, 95, 70], ⟨236, true, (153649/1000000)⟩⟩, ⟨.polynomial 53, [16, 94, 15, 12, 87, 95, 40], ⟨46, true, (8571/50000)⟩⟩, ⟨.polynomial 15, [97, 91, 10, 101, 96, 47, 67], ⟨36, true, (8231/62500)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (8231/62500)⟩, ⟨46, true, (8571/50000)⟩, ⟨236, true, (153649/1000000)⟩, ⟨579, true, (142011/1000000)⟩, ⟨347, true, (139199/1000000)⟩, ⟨149, true, (92113/500000)⟩, ⟨139, true, (217347/1000000)⟩, ⟨157, true, (22469/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [98, 91, 8, 102, 20, 48, 68], ⟨39, true, (18259/50000)⟩⟩, ⟨.polynomial 54, [24, 92, 17, 103, 21, 94, 75], ⟨125, true, (96689/250000)⟩⟩, ⟨.polynomial 55, [95, 10, 7, 15, 93, 20, 44], ⟨249, true, (240853/500000)⟩⟩, ⟨.polynomial 56, [26, 9, 19, 47, 23, 92, 45], ⟨49, true, (500267/1000000)⟩⟩, ⟨.polynomial 19, [44, 10, 42, 93, 20, 89, 46], ⟨469, true, (49737/200000)⟩⟩, ⟨.polynomial 57, [10, 7, 96, 42, 2, 90, 75], ⟨369, true, (7317/40000)⟩⟩, ⟨.polynomial 58, [104, 59, 27, 10, 50, 90, 48], ⟨47, true, (46921/250000)⟩⟩, ⟨.polynomial 59, [20, 60, 5, 11, 55, 91, 49], ⟨247, true, (80081/500000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (80081/500000)⟩, ⟨47, true, (46921/250000)⟩, ⟨369, true, (7317/40000)⟩, ⟨469, true, (49737/200000)⟩, ⟨49, true, (500267/1000000)⟩, ⟨249, true, (240853/500000)⟩, ⟨125, true, (96689/250000)⟩, ⟨39, true, (18259/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨247, true, (80081/500000)⟩, ⟨47, true, (46921/250000)⟩, ⟨369, true, (7317/40000)⟩, ⟨469, true, (49737/200000)⟩, ⟨49, true, (500267/1000000)⟩, ⟨249, true, (240853/500000)⟩, ⟨39, true, (18259/50000)⟩, ⟨36, true, (8231/62500)⟩, ⟨46, true, (8571/50000)⟩, ⟨236, true, (153649/1000000)⟩, ⟨579, true, (142011/1000000)⟩, ⟨347, true, (139199/1000000)⟩, ⟨149, true, (92113/500000)⟩, ⟨139, true, (217347/1000000)⟩, ⟨157, true, (22469/125000)⟩, ⟨359, true, (200167/500000)⟩, ⟨57, true, (95757/500000)⟩, ⟨234, true, (111949/1000000)⟩, ⟨235, true, (123031/500000)⟩, ⟨59, true, (1087/3125)⟩, ⟨57, false, (346817/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨569, true, (2023/12500)⟩, ⟨456, true, (82563/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (173359/250000)⟩, ⟨134, false, (159809/250000)⟩, ⟨123, true, (82783/250000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 28, 33, 42, 46, 48, 49, 50, 51, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [56, 51, 50, 11, 13, 53, 32], ⟨147, true, (110471/1000000)⟩⟩, ⟨.polynomial 22, [73, 23, 6, 67, 70, 24, 44], ⟨256, true, (38913/200000)⟩⟩, ⟨.polynomial 60, [70, 12, 6, 57, 8, 55, 22], ⟨349, true, (348221/1000000)⟩⟩, ⟨.polynomial 61, [20, 17, 65, 58, 30, 56, 29], ⟨257, true, (76109/500000)⟩⟩, ⟨.polynomial 23, [71, 53, 19, 69, 23, 58, 50], ⟨156, true, (144543/1000000)⟩⟩, ⟨.polynomial 24, [12, 69, 7], ⟨39, true, (407621/1000000)⟩⟩, ⟨.polynomial 25, [7, 22, 59], ⟨45, true, (236099/500000)⟩⟩, ⟨.polynomial 26, [15, 71, 10], ⟨49, true, (102621/200000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (102621/200000)⟩, ⟨45, true, (236099/500000)⟩, ⟨39, true, (407621/1000000)⟩, ⟨156, true, (144543/1000000)⟩, ⟨257, true, (76109/500000)⟩, ⟨349, true, (348221/1000000)⟩, ⟨256, true, (38913/200000)⟩, ⟨147, true, (110471/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [74, 73, 3], ⟨15, true, (330543/1000000)⟩⟩, ⟨.polynomial 29, [18, 70, 63], ⟨123, true, (339649/1000000)⟩⟩, ⟨.polynomial 30, [8, 71, 5], ⟨125, true, (108027/250000)⟩⟩, ⟨.polynomial 31, [22, 66, 64], ⟨345, true, (325199/1000000)⟩⟩, ⟨.polynomial 62, [37, 25, 36], ⟨359, false, (725089/1000000)⟩⟩, ⟨.polynomial 32, [66, 12, 27], ⟨145, true, (383223/1000000)⟩⟩, ⟨.polynomial 33, [67, 65, 24], ⟨459, true, (328011/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (330543/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (330543/1000000)⟩, ⟨459, true, (328011/1000000)⟩, ⟨145, true, (383223/1000000)⟩, ⟨359, false, (725089/1000000)⟩, ⟨345, true, (325199/1000000)⟩, ⟨125, true, (108027/250000)⟩, ⟨123, true, (339649/1000000)⟩, ⟨15, true, (330543/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [2], ⟨134, false, (616777/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (674801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 77, 82, 88, 85, 36, 33], ⟨356, true, (330673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 78, 83, 89, 35, 15, 29], ⟨567, true, (76763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [67, 74, 85, 27, 21, 31, 19], ⟨467, true, (125531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 75, 86, 28, 13, 18, 33], ⟨469, true, (25429/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [69, 76, 87, 29, 41, 37, 72], ⟨569, true, (34583/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [65, 18, 88, 89, 91, 11, 81], ⟨346, true, (15611/50000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (15611/50000)⟩, ⟨569, true, (34583/200000)⟩, ⟨469, true, (25429/100000)⟩, ⟨467, true, (125531/1000000)⟩, ⟨567, true, (76763/500000)⟩, ⟨356, true, (330673/1000000)⟩, ⟨135, false, (674801/1000000)⟩, ⟨134, false, (616777/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 1, 88, 90, 91, 18], ⟨36, true, (33359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [65, 78, 21, 25, 85, 37, 75], ⟨179, true, (69097/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [60, 79, 81, 37, 93, 19], ⟨57, true, (198617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [61, 80, 82, 38, 2, 35, 93], ⟨67, true, (116543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [62, 81, 83, 39, 84, 14], ⟨157, true, (180993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [63, 82, 84, 40, 44, 14], ⟨579, true, (9017/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [64, 83, 85, 41, 32, 8, 7], ⟨679, true, (23877/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [60, 1, 82, 84, 99, 98, 25], ⟨37, true, (179013/500000)⟩⟩]
def state14 : List Endpoint := [⟨37, true, (179013/500000)⟩, ⟨679, true, (23877/125000)⟩, ⟨579, true, (9017/62500)⟩, ⟨157, true, (180993/1000000)⟩, ⟨67, true, (116543/1000000)⟩, ⟨57, true, (198617/1000000)⟩, ⟨179, true, (69097/500000)⟩, ⟨36, true, (33359/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [61, 2, 83, 85, 25, 24], ⟨47, true, (197611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [62, 3, 84, 86, 78, 52], ⟨57, false, (343467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [63, 4, 85, 87, 20, 46], ⟨147, true, (113807/1000000)⟩⟩, ⟨.polynomial 38, [10, 99, 37], ⟨39, true, (409361/1000000)⟩⟩, ⟨.polynomial 39, [3, 9, 89], ⟨45, true, (122307/250000)⟩⟩, ⟨.polynomial 40, [45, 101, 15], ⟨49, true, (51871/100000)⟩⟩, ⟨.polynomial 42, [104, 102, 15], ⟨59, true, (71783/200000)⟩⟩, ⟨.polynomial 43, [11, 103, 8], ⟨79, true, (400559/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (400559/1000000)⟩, ⟨59, true, (71783/200000)⟩, ⟨49, true, (51871/100000)⟩, ⟨45, true, (122307/250000)⟩, ⟨39, true, (409361/1000000)⟩, ⟨147, true, (113807/1000000)⟩, ⟨57, false, (343467/1000000)⟩, ⟨47, true, (197611/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨79, true, (400559/1000000)⟩, ⟨59, true, (71783/200000)⟩, ⟨49, true, (51871/100000)⟩, ⟨45, true, (122307/250000)⟩, ⟨39, true, (409361/1000000)⟩, ⟨147, true, (113807/1000000)⟩, ⟨57, false, (343467/1000000)⟩, ⟨37, true, (179013/500000)⟩, ⟨579, true, (9017/62500)⟩, ⟨157, true, (180993/1000000)⟩, ⟨179, true, (69097/500000)⟩, ⟨346, true, (15611/50000)⟩, ⟨569, true, (34583/200000)⟩, ⟨467, true, (125531/1000000)⟩, ⟨567, true, (76763/500000)⟩, ⟨356, true, (330673/1000000)⟩, ⟨135, false, (674801/1000000)⟩, ⟨134, false, (616777/1000000)⟩, ⟨13, true, (330543/1000000)⟩, ⟨359, false, (725089/1000000)⟩, ⟨345, true, (325199/1000000)⟩, ⟨125, true, (108027/250000)⟩, ⟨123, true, (339649/1000000)⟩, ⟨15, true, (330543/1000000)⟩, ⟨156, true, (144543/1000000)⟩, ⟨149, true, (92113/500000)⟩, ⟨234, true, (111949/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 35, 52, 57, 61, 64, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [53, 5, 9], ⟨145, true, (1939/5000)⟩⟩, ⟨.polynomial 63, [54, 14, 15], ⟨456, true, (372057/1000000)⟩⟩, ⟨.polynomial 45, [55, 53, 10], ⟨459, true, (10321/31250)⟩⟩, ⟨.polynomial 64, [75, 4, 72, 6, 46], ⟨25, true, (232029/1000000)⟩⟩, ⟨.polynomial 46, [71, 68, 8, 70, 45], ⟨36, true, (33421/250000)⟩⟩, ⟨.polynomial 47, [31, 61, 27, 25, 22], ⟨235, true, (27537/100000)⟩⟩, ⟨.polynomial 48, [0, 63, 69, 26, 39], ⟨234, true, (59481/500000)⟩⟩, ⟨.polynomial 50, [10, 58, 9, 60, 37], ⟨47, true, (202151/1000000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (202151/1000000)⟩, ⟨234, true, (59481/500000)⟩, ⟨235, true, (27537/100000)⟩, ⟨36, true, (33421/250000)⟩, ⟨25, true, (232029/1000000)⟩, ⟨459, true, (10321/31250)⟩, ⟨456, true, (372057/1000000)⟩, ⟨145, true, (1939/5000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 65, [7, 59, 61, 33, 38], ⟨147, true, (28681/250000)⟩⟩, ⟨.polynomial 6, [76, 62, 12, 64, 43], ⟨57, true, (20199/100000)⟩⟩, ⟨.polynomial 7, [77, 7, 11, 30, 55], ⟨359, true, (105771/250000)⟩⟩, ⟨.polynomial 8, [67, 64, 66, 10, 45], ⟨157, true, (181899/1000000)⟩⟩, ⟨.polynomial 11, [34, 62, 72, 68, 49], ⟨139, true, (21831/100000)⟩⟩, ⟨.polynomial 12, [75, 63, 73, 12, 50], ⟨149, true, (93951/500000)⟩⟩, ⟨.polynomial 66, [72, 38, 68, 13, 30], ⟨146, true, (29669/200000)⟩⟩, ⟨.polynomial 51, [22, 68, 7, 70, 21], ⟨347, true, (75839/500000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (75839/500000)⟩, ⟨146, true, (29669/200000)⟩, ⟨149, true, (93951/500000)⟩, ⟨139, true, (21831/100000)⟩, ⟨157, true, (181899/1000000)⟩, ⟨359, true, (105771/250000)⟩, ⟨57, true, (20199/100000)⟩, ⟨147, true, (28681/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [6, 67, 16, 69, 43], ⟨579, true, (7773/50000)⟩⟩, ⟨.polynomial 13, [39, 83, 71, 13, 78, 84, 59], ⟨236, true, (156679/1000000)⟩⟩, ⟨.polynomial 53, [38, 83, 17, 13, 76, 84, 34], ⟨46, true, (182703/1000000)⟩⟩, ⟨.polynomial 15, [86, 80, 34, 90, 85, 41, 56], ⟨36, true, (135749/1000000)⟩⟩, ⟨.polynomial 55, [82, 9, 6, 14, 80, 40, 36], ⟨249, true, (261923/500000)⟩⟩, ⟨.polynomial 56, [24, 8, 18, 39, 22, 79, 37], ⟨49, true, (277849/500000)⟩⟩, ⟨.polynomial 19, [20, 9, 34, 80, 19, 76, 38], ⟨469, true, (279411/1000000)⟩⟩, ⟨.polynomial 57, [9, 5, 83, 34, 2, 77, 62], ⟨369, true, (189569/1000000)⟩⟩]
def state18 : List Endpoint := [⟨369, true, (189569/1000000)⟩, ⟨469, true, (279411/1000000)⟩, ⟨49, true, (277849/500000)⟩, ⟨249, true, (261923/500000)⟩, ⟨36, true, (135749/1000000)⟩, ⟨46, true, (182703/1000000)⟩, ⟨236, true, (156679/1000000)⟩, ⟨579, true, (7773/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 67, [21, 31, 25, 8, 2, 79, 69], ⟨379, true, (325167/1000000)⟩⟩, ⟨.polynomial 58, [92, 16, 48, 9, 43, 78, 41], ⟨47, true, (210043/1000000)⟩⟩, ⟨.polynomial 59, [20, 17, 47, 10, 48, 79, 42], ⟨247, true, (5961/31250)⟩⟩, ⟨.polynomial 21, [83, 78, 77, 11, 14, 80, 46], ⟨147, true, (14437/125000)⟩⟩, ⟨.polynomial 22, [100, 40, 7, 94, 97, 26, 71], ⟨256, true, (21529/100000)⟩⟩, ⟨.polynomial 61, [22, 17, 91, 84, 51, 82, 46], ⟨257, true, (161503/1000000)⟩⟩, ⟨.polynomial 68, [33, 79, 27, 95, 31, 15, 73], ⟨156, true, (77219/500000)⟩⟩, ⟨.polynomial 24, [11, 95, 7], ⟨39, true, (209159/500000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (209159/500000)⟩, ⟨156, true, (77219/500000)⟩, ⟨257, true, (161503/1000000)⟩, ⟨256, true, (21529/100000)⟩, ⟨147, true, (14437/125000)⟩, ⟨247, true, (5961/31250)⟩, ⟨47, true, (210043/1000000)⟩, ⟨379, true, (325167/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨39, true, (209159/500000)⟩, ⟨156, true, (77219/500000)⟩, ⟨257, true, (161503/1000000)⟩, ⟨256, true, (21529/100000)⟩, ⟨147, true, (14437/125000)⟩, ⟨247, true, (5961/31250)⟩, ⟨47, true, (210043/1000000)⟩, ⟨379, true, (325167/1000000)⟩, ⟨469, true, (279411/1000000)⟩, ⟨49, true, (277849/500000)⟩, ⟨249, true, (261923/500000)⟩, ⟨36, true, (135749/1000000)⟩, ⟨46, true, (182703/1000000)⟩, ⟨236, true, (156679/1000000)⟩, ⟨579, true, (7773/50000)⟩, ⟨347, true, (75839/500000)⟩, ⟨146, true, (29669/200000)⟩, ⟨149, true, (93951/500000)⟩, ⟨139, true, (21831/100000)⟩, ⟨157, true, (181899/1000000)⟩, ⟨359, true, (105771/250000)⟩, ⟨57, true, (20199/100000)⟩, ⟨234, true, (59481/500000)⟩, ⟨235, true, (27537/100000)⟩, ⟨79, true, (400559/1000000)⟩, ⟨59, true, (71783/200000)⟩, ⟨179, true, (69097/500000)⟩, ⟨135, false, (674801/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 32, 33, 42, 48, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [6, 21, 54], ⟨45, true, (505033/1000000)⟩⟩, ⟨.polynomial 27, [67, 66, 2], ⟨15, true, (170219/500000)⟩⟩, ⟨.polynomial 29, [15, 64, 57], ⟨123, true, (342679/1000000)⟩⟩, ⟨.polynomial 69, [8, 5, 57], ⟨245, true, (89051/200000)⟩⟩, ⟨.polynomial 30, [7, 66, 5], ⟨125, true, (57841/125000)⟩⟩, ⟨.polynomial 31, [20, 61, 59], ⟨345, true, (168839/500000)⟩⟩, ⟨.polynomial 62, [33, 24, 35], ⟨359, false, (705491/1000000)⟩⟩, ⟨.polynomial 32, [61, 11, 26], ⟨145, true, (78079/200000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (78079/200000)⟩, ⟨359, false, (705491/1000000)⟩, ⟨345, true, (168839/500000)⟩, ⟨125, true, (57841/125000)⟩, ⟨245, true, (89051/200000)⟩, ⟨123, true, (342679/1000000)⟩, ⟨15, true, (170219/500000)⟩, ⟨45, true, (505033/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [62, 60, 22], ⟨459, true, (17073/50000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (170219/500000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (121921/200000)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (331161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 72, 76, 82, 79, 35, 32], ⟨356, true, (44133/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [62, 73, 77, 83, 12, 9, 4], ⟨456, true, (15721/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 74, 78, 84, 35, 16, 28], ⟨567, true, (165599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [63, 70, 80, 26, 40, 35, 66], ⟨569, true, (44431/250000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (44431/250000)⟩, ⟨567, true, (165599/1000000)⟩, ⟨456, true, (15721/40000)⟩, ⟨356, true, (44133/125000)⟩, ⟨135, false, (331161/500000)⟩, ⟨134, false, (121921/200000)⟩, ⟨13, true, (170219/500000)⟩, ⟨459, true, (17073/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 71, 81, 27, 40, 23, 42], ⟨679, true, (202069/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 33, 82, 29, 90, 39, 14], ⟨236, true, (78477/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [61, 19, 83, 84, 86, 12, 77], ⟨346, true, (156997/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 73, 21, 24, 80, 36, 70], ⟨179, true, (70141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [55, 74, 76, 35, 87, 19], ⟨57, true, (205121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [56, 75, 77, 36, 32, 33, 87], ⟨67, true, (29809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 76, 78, 37, 79, 14], ⟨157, true, (182413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [54, 37, 75, 77, 91, 90, 23], ⟨37, true, (360171/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (360171/1000000)⟩, ⟨157, true, (182413/1000000)⟩, ⟨67, true, (29809/250000)⟩, ⟨57, true, (205121/1000000)⟩, ⟨179, true, (70141/500000)⟩, ⟨346, true, (156997/500000)⟩, ⟨236, true, (78477/500000)⟩, ⟨679, true, (202069/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [55, 38, 76, 78, 23, 33], ⟨47, true, (212739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [56, 39, 77, 79, 71, 50], ⟨57, false, (68249/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [57, 40, 78, 80, 22, 36], ⟨247, true, (194361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [58, 41, 79, 81, 19, 44], ⟨147, true, (57991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,6, true⟩, [59, 42, 80, 82, 14, 36], ⟨467, true, (134863/1000000)⟩⟩, ⟨.polynomial 39, [4, 8, 83], ⟨45, true, (25543/50000)⟩⟩, ⟨.polynomial 42, [96, 94, 14], ⟨59, true, (90931/250000)⟩⟩, ⟨.polynomial 43, [9, 95, 14], ⟨79, true, (82861/200000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (82861/200000)⟩, ⟨59, true, (90931/250000)⟩, ⟨45, true, (25543/50000)⟩, ⟨467, true, (134863/1000000)⟩, ⟨147, true, (57991/500000)⟩, ⟨247, true, (194361/1000000)⟩, ⟨57, false, (68249/200000)⟩, ⟨47, true, (212739/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [14, 94, 87], ⟨123, true, (171477/500000)⟩⟩, ⟨.polynomial 71, [6, 35, 87], ⟨245, true, (14027/31250)⟩⟩, ⟨.polynomial 44, [88, 6, 11], ⟨145, true, (78279/200000)⟩⟩, ⟨.polynomial 63, [89, 6, 20], ⟨456, true, (196731/500000)⟩⟩, ⟨.polynomial 64, [108, 5, 105, 6, 80], ⟨25, true, (60039/250000)⟩⟩, ⟨.polynomial 47, [59, 94, 4, 31, 26], ⟨235, true, (293497/1000000)⟩⟩, ⟨.polynomial 48, [0, 96, 101, 32, 72], ⟨234, true, (5001/40000)⟩⟩, ⟨.polynomial 72, [1, 57, 6, 59, 27], ⟨239, true, (63163/200000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (63163/200000)⟩, ⟨234, true, (5001/40000)⟩, ⟨235, true, (293497/1000000)⟩, ⟨25, true, (60039/250000)⟩, ⟨456, true, (196731/500000)⟩, ⟨145, true, (78279/200000)⟩, ⟨245, true, (14027/31250)⟩, ⟨123, true, (171477/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨239, true, (63163/200000)⟩, ⟨234, true, (5001/40000)⟩, ⟨235, true, (293497/1000000)⟩, ⟨25, true, (60039/250000)⟩, ⟨456, true, (196731/500000)⟩, ⟨145, true, (78279/200000)⟩, ⟨245, true, (14027/31250)⟩, ⟨123, true, (171477/500000)⟩, ⟨79, true, (82861/200000)⟩, ⟨59, true, (90931/250000)⟩, ⟨45, true, (25543/50000)⟩, ⟨57, false, (68249/200000)⟩, ⟨37, true, (360171/1000000)⟩, ⟨179, true, (70141/500000)⟩, ⟨346, true, (156997/500000)⟩, ⟨569, true, (44431/250000)⟩, ⟨356, true, (44133/125000)⟩, ⟨135, false, (331161/500000)⟩, ⟨134, false, (121921/200000)⟩, ⟨13, true, (170219/500000)⟩, ⟨459, true, (17073/50000)⟩, ⟨359, false, (705491/1000000)⟩, ⟨345, true, (168839/500000)⟩, ⟨125, true, (57841/125000)⟩, ⟨15, true, (170219/500000)⟩, ⟨156, true, (77219/500000)⟩, ⟨256, true, (21529/100000)⟩, ⟨49, true, (277849/500000)⟩, ⟨249, true, (261923/500000)⟩, ⟨36, true, (135749/1000000)⟩, ⟨149, true, (93951/500000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 20, 21, 24, 27, 28, 29, 30, 31, 33, 34, 35, 38, 41, 43, 49, 50, 51, 57, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [10, 54, 27, 56, 33], ⟨47, true, (213907/1000000)⟩⟩, ⟨.polynomial 65, [6, 55, 57, 31, 34], ⟨147, true, (116183/1000000)⟩⟩, ⟨.polynomial 6, [71, 58, 12, 60, 39], ⟨57, true, (8251/40000)⟩⟩, ⟨.polynomial 7, [72, 23, 12, 25, 51], ⟨359, true, (44053/100000)⟩⟩, ⟨.polynomial 73, [10, 57, 27, 24, 39], ⟨259, true, (179319/500000)⟩⟩, ⟨.polynomial 8, [64, 61, 63, 10, 42], ⟨157, true, (182611/1000000)⟩⟩, ⟨.polynomial 74, [13, 11, 29, 67, 23], ⟨124, true, (512193/1000000)⟩⟩, ⟨.polynomial 11, [14, 60, 70, 66, 47], ⟨139, true, (54671/250000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (54671/250000)⟩, ⟨124, true, (512193/1000000)⟩, ⟨157, true, (182611/1000000)⟩, ⟨259, true, (179319/500000)⟩, ⟨359, true, (44053/100000)⟩, ⟨57, true, (8251/40000)⟩, ⟨147, true, (116183/1000000)⟩, ⟨47, true, (213907/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [69, 33, 65, 13, 25], ⟨146, true, (19783/125000)⟩⟩, ⟨.polynomial 51, [21, 65, 8, 67, 20], ⟨347, true, (78227/500000)⟩⟩, ⟨.polynomial 52, [7, 64, 18, 66, 41], ⟨579, true, (10007/62500)⟩⟩, ⟨.polynomial 75, [39, 64, 74, 31, 50], ⟨149, true, (192813/1000000)⟩⟩, ⟨.polynomial 13, [19, 80, 69, 15, 76, 81, 57], ⟨236, true, (31661/200000)⟩⟩, ⟨.polynomial 53, [35, 80, 18, 42, 74, 81, 30], ⟨46, true, (47461/250000)⟩⟩, ⟨.polynomial 15, [83, 78, 30, 87, 82, 21, 54], ⟨36, true, (69327/500000)⟩⟩, ⟨.polynomial 76, [37, 79, 20, 2, 76, 41, 32], ⟨246, true, (11399/40000)⟩⟩]
def state26 : List Endpoint := [⟨246, true, (11399/40000)⟩, ⟨36, true, (69327/500000)⟩, ⟨46, true, (47461/250000)⟩, ⟨236, true, (31661/200000)⟩, ⟨149, true, (192813/1000000)⟩, ⟨579, true, (10007/62500)⟩, ⟨347, true, (78227/500000)⟩, ⟨146, true, (19783/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 77, [38, 79, 21, 16, 77, 11, 33], ⟨249, true, (568773/1000000)⟩⟩, ⟨.polynomial 56, [27, 9, 37, 36, 26, 78, 34], ⟨49, true, (587489/1000000)⟩⟩, ⟨.polynomial 19, [22, 10, 33, 79, 38, 75, 35], ⟨469, true, (296741/1000000)⟩⟩, ⟨.polynomial 57, [7, 6, 82, 33, 2, 76, 61], ⟨369, true, (196171/1000000)⟩⟩, ⟨.polynomial 58, [89, 18, 44, 10, 39, 76, 37], ⟨47, true, (1383/6250)⟩⟩, ⟨.polynomial 59, [23, 19, 44, 11, 28, 77, 38], ⟨247, true, (104473/500000)⟩⟩, ⟨.polynomial 21, [81, 76, 75, 12, 14, 78, 43], ⟨147, true, (119383/1000000)⟩⟩, ⟨.polynomial 22, [97, 38, 6, 91, 94, 27, 69], ⟨256, true, (114163/500000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (114163/500000)⟩, ⟨147, true, (119383/1000000)⟩, ⟨247, true, (104473/500000)⟩, ⟨47, true, (1383/6250)⟩, ⟨369, true, (196171/1000000)⟩, ⟨469, true, (296741/1000000)⟩, ⟨49, true, (587489/1000000)⟩, ⟨249, true, (568773/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [25, 18, 17, 82, 31, 80, 42], ⟨257, true, (167911/1000000)⟩⟩, ⟨.polynomial 68, [35, 77, 45, 92, 34, 16, 71], ⟨156, true, (81617/500000)⟩⟩, ⟨.polynomial 78, [96, 15, 48, 34, 95, 80, 74], ⟨379, true, (4251/12500)⟩⟩, ⟨.polynomial 24, [12, 93, 7], ⟨39, true, (17113/40000)⟩⟩, ⟨.polynomial 25, [7, 25, 84], ⟨45, true, (104111/200000)⟩⟩, ⟨.polynomial 27, [97, 96, 3], ⟨15, true, (174617/500000)⟩⟩, ⟨.polynomial 29, [17, 94, 87], ⟨123, true, (68861/200000)⟩⟩, ⟨.polynomial 69, [9, 6, 87], ⟨245, true, (469857/1000000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (469857/1000000)⟩, ⟨123, true, (68861/200000)⟩, ⟨15, true, (174617/500000)⟩, ⟨45, true, (104111/200000)⟩, ⟨39, true, (17113/40000)⟩, ⟨379, true, (4251/12500)⟩, ⟨156, true, (81617/500000)⟩, ⟨257, true, (167911/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨245, true, (469857/1000000)⟩, ⟨123, true, (68861/200000)⟩, ⟨15, true, (174617/500000)⟩, ⟨45, true, (104111/200000)⟩, ⟨39, true, (17113/40000)⟩, ⟨379, true, (4251/12500)⟩, ⟨156, true, (81617/500000)⟩, ⟨257, true, (167911/1000000)⟩, ⟨256, true, (114163/500000)⟩, ⟨147, true, (119383/1000000)⟩, ⟨469, true, (296741/1000000)⟩, ⟨49, true, (587489/1000000)⟩, ⟨249, true, (568773/1000000)⟩, ⟨246, true, (11399/40000)⟩, ⟨36, true, (69327/500000)⟩, ⟨46, true, (47461/250000)⟩, ⟨579, true, (10007/62500)⟩, ⟨347, true, (78227/500000)⟩, ⟨146, true, (19783/125000)⟩, ⟨139, true, (54671/250000)⟩, ⟨157, true, (182611/1000000)⟩, ⟨359, true, (44053/100000)⟩, ⟨57, true, (8251/40000)⟩, ⟨234, true, (5001/40000)⟩, ⟨79, true, (82861/200000)⟩, ⟨59, true, (90931/250000)⟩, ⟨179, true, (70141/500000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 33, 40, 41, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [13, 60, 18], ⟨124, true, (536239/1000000)⟩⟩, ⟨.polynomial 30, [9, 61, 7], ⟨125, true, (6057/12500)⟩⟩, ⟨.polynomial 31, [19, 56, 54], ⟨345, true, (171227/500000)⟩⟩, ⟨.polynomial 32, [55, 12, 23], ⟨145, true, (197497/500000)⟩⟩, ⟨.polynomial 33, [56, 54, 20], ⟨459, true, (5408/15625)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (174617/500000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (302503/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨135, false, (328773/500000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (328773/500000)⟩, ⟨134, false, (302503/500000)⟩, ⟨13, true, (174617/500000)⟩, ⟨459, true, (5408/15625)⟩, ⟨145, true, (197497/500000)⟩, ⟨345, true, (171227/500000)⟩, ⟨125, true, (6057/12500)⟩, ⟨124, true, (536239/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [55, 66, 70, 76, 11, 8, 3], ⟨456, true, (403621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 67, 71, 77, 31, 16, 25], ⟨567, true, (170519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 63, 73, 24, 34, 15, 36], ⟨679, true, (207637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [54, 29, 74, 26, 81, 34, 12], ⟨236, true, (16049/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [55, 30, 75, 27, 37, 7, 61], ⟨569, true, (181393/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [54, 19, 76, 77, 79, 10, 70], ⟨346, true, (314673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [47, 66, 68, 31, 79, 17], ⟨57, true, (52049/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [48, 67, 69, 32, 29, 30, 79], ⟨67, true, (60613/500000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (60613/500000)⟩, ⟨57, true, (52049/250000)⟩, ⟨346, true, (314673/1000000)⟩, ⟨569, true, (181393/1000000)⟩, ⟨236, true, (16049/100000)⟩, ⟨679, true, (207637/1000000)⟩, ⟨567, true, (170519/1000000)⟩, ⟨456, true, (403621/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 68, 70, 33, 71, 12], ⟨157, true, (45831/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [46, 33, 67, 69, 83, 82, 21], ⟨37, true, (181039/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [47, 34, 68, 70, 21, 29], ⟨47, true, (55557/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [48, 35, 69, 71, 63, 44], ⟨57, false, (340281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,6, true⟩, [49, 36, 70, 72, 11, 30], ⟨467, true, (140463/1000000)⟩⟩, ⟨.polynomial 39, [2, 6, 73], ⟨45, true, (16357/31250)⟩⟩, ⟨.polynomial 42, [86, 84, 9], ⟨59, true, (367393/1000000)⟩⟩, ⟨.polynomial 43, [7, 85, 12], ⟨79, true, (421863/1000000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (421863/1000000)⟩, ⟨59, true, (367393/1000000)⟩, ⟨45, true, (16357/31250)⟩, ⟨467, true, (140463/1000000)⟩, ⟨57, false, (340281/1000000)⟩, ⟨47, true, (55557/250000)⟩, ⟨37, true, (181039/500000)⟩, ⟨157, true, (45831/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [12, 84, 77], ⟨123, true, (34649/100000)⟩⟩, ⟨.polynomial 44, [77, 34, 8], ⟨145, true, (395707/1000000)⟩⟩, ⟨.polynomial 63, [78, 5, 16], ⟨456, true, (201991/500000)⟩⟩, ⟨.polynomial 80, [97, 38, 94, 93, 72], ⟨24, true, (81303/500000)⟩⟩, ⟨.polynomial 47, [51, 83, 3, 25, 21], ⟨235, true, (305753/1000000)⟩⟩, ⟨.polynomial 48, [0, 85, 90, 26, 61], ⟨234, true, (64199/500000)⟩⟩, ⟨.polynomial 72, [1, 49, 5, 51, 22], ⟨239, true, (16691/50000)⟩⟩, ⟨.polynomial 50, [9, 81, 42, 83, 60], ⟨47, true, (222803/1000000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (222803/1000000)⟩, ⟨239, true, (16691/50000)⟩, ⟨234, true, (64199/500000)⟩, ⟨235, true, (305753/1000000)⟩, ⟨24, true, (81303/500000)⟩, ⟨456, true, (201991/500000)⟩, ⟨145, true, (395707/1000000)⟩, ⟨123, true, (34649/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [97, 84, 10, 86, 65], ⟨57, true, (52191/250000)⟩⟩, ⟨.polynomial 7, [98, 28, 10, 30, 77], ⟨359, true, (89689/200000)⟩⟩, ⟨.polynomial 81, [73, 26, 32, 31, 8], ⟨235, false, (727223/1000000)⟩⟩, ⟨.polynomial 8, [90, 87, 89, 9, 68], ⟨157, true, (36693/200000)⟩⟩, ⟨.polynomial 11, [11, 85, 95, 91, 72], ⟨139, true, (219083/1000000)⟩⟩, ⟨.polynomial 66, [94, 43, 90, 11, 29], ⟨146, true, (3319/20000)⟩⟩, ⟨.polynomial 51, [20, 90, 6, 92, 18], ⟨347, true, (3197/20000)⟩⟩, ⟨.polynomial 52, [6, 89, 15, 91, 66], ⟨579, true, (10169/62500)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (10169/62500)⟩, ⟨347, true, (3197/20000)⟩, ⟨146, true, (3319/20000)⟩, ⟨139, true, (219083/1000000)⟩, ⟨157, true, (36693/200000)⟩, ⟨235, false, (727223/1000000)⟩, ⟨359, true, (89689/200000)⟩, ⟨57, true, (52191/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨579, true, (10169/62500)⟩, ⟨347, true, (3197/20000)⟩, ⟨146, true, (3319/20000)⟩, ⟨139, true, (219083/1000000)⟩, ⟨157, true, (36693/200000)⟩, ⟨235, false, (727223/1000000)⟩, ⟨359, true, (89689/200000)⟩, ⟨57, true, (52191/250000)⟩, ⟨239, true, (16691/50000)⟩, ⟨234, true, (64199/500000)⟩, ⟨235, true, (305753/1000000)⟩, ⟨24, true, (81303/500000)⟩, ⟨456, true, (201991/500000)⟩, ⟨145, true, (395707/1000000)⟩, ⟨123, true, (34649/100000)⟩, ⟨59, true, (367393/1000000)⟩, ⟨45, true, (16357/31250)⟩, ⟨37, true, (181039/500000)⟩, ⟨346, true, (314673/1000000)⟩, ⟨569, true, (181393/1000000)⟩, ⟨236, true, (16049/100000)⟩, ⟨135, false, (328773/500000)⟩, ⟨134, false, (302503/500000)⟩, ⟨13, true, (174617/500000)⟩, ⟨459, true, (5408/15625)⟩, ⟨345, true, (171227/500000)⟩, ⟨125, true, (6057/12500)⟩, ⟨124, true, (536239/1000000)⟩, ⟨15, true, (174617/500000)⟩, ⟨256, true, (114163/500000)⟩, ⟨147, true, (119383/1000000)⟩, ⟨249, true, (568773/1000000)⟩, ⟨36, true, (69327/500000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 26, 27, 28, 32, 33, 34, 35, 37, 38, 39, 42, 48, 49, 52, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [31, 54, 64, 24, 41], ⟨149, true, (100073/500000)⟩⟩, ⟨.polynomial 53, [26, 69, 14, 33, 63, 70, 22], ⟨46, true, (194537/1000000)⟩⟩, ⟨.polynomial 82, [73, 67, 20, 76, 0, 16, 45], ⟨36, true, (141143/1000000)⟩⟩, ⟨.polynomial 76, [28, 68, 16, 23, 65, 32, 24], ⟨246, true, (298857/1000000)⟩⟩, ⟨.polynomial 55, [31, 10, 3, 14, 68, 29, 25], ⟨249, true, (151021/250000)⟩⟩, ⟨.polynomial 56, [21, 8, 29, 28, 20, 67, 26], ⟨49, true, (302881/500000)⟩⟩, ⟨.polynomial 57, [5, 26, 70, 24, 1, 64, 49], ⟨369, true, (50497/250000)⟩⟩, ⟨.polynomial 67, [31, 24, 22, 8, 1, 66, 56], ⟨379, true, (348381/1000000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (348381/1000000)⟩, ⟨369, true, (50497/250000)⟩, ⟨49, true, (302881/500000)⟩, ⟨249, true, (151021/250000)⟩, ⟨246, true, (298857/1000000)⟩, ⟨36, true, (141143/1000000)⟩, ⟨46, true, (194537/1000000)⟩, ⟨149, true, (100073/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [78, 38, 36, 9, 31, 65, 29], ⟨47, true, (230609/1000000)⟩⟩, ⟨.polynomial 59, [19, 39, 35, 10, 23, 66, 30], ⟨247, true, (111157/500000)⟩⟩, ⟨.polynomial 83, [36, 65, 64, 0, 74, 67, 51], ⟨147, true, (61389/500000)⟩⟩, ⟨.polynomial 22, [22, 30, 6, 80, 83, 23, 58], ⟨256, true, (236669/1000000)⟩⟩, ⟨.polynomial 61, [21, 16, 39, 71, 26, 69, 34], ⟨257, true, (87313/500000)⟩⟩, ⟨.polynomial 68, [29, 66, 37, 81, 28, 15, 60], ⟨156, true, (84603/500000)⟩⟩, ⟨.polynomial 24, [11, 81, 7], ⟨39, true, (436131/1000000)⟩⟩, ⟨.polynomial 25, [6, 22, 72], ⟨45, true, (532373/1000000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (532373/1000000)⟩, ⟨39, true, (436131/1000000)⟩, ⟨156, true, (84603/500000)⟩, ⟨257, true, (87313/500000)⟩, ⟨256, true, (236669/1000000)⟩, ⟨147, true, (61389/500000)⟩, ⟨247, true, (111157/500000)⟩, ⟨47, true, (230609/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [85, 84, 2], ⟨15, true, (177603/500000)⟩⟩, ⟨.polynomial 69, [7, 4, 74], ⟨245, true, (24497/50000)⟩⟩, ⟨.polynomial 79, [14, 83, 20], ⟨124, true, (557807/1000000)⟩⟩, ⟨.polynomial 30, [7, 84, 5], ⟨125, true, (3991/8000)⟩⟩, ⟨.polynomial 31, [21, 79, 77], ⟨345, true, (6917/20000)⟩⟩, ⟨.polynomial 32, [78, 10, 25], ⟨145, true, (399243/1000000)⟩⟩, ⟨.polynomial 33, [79, 77, 22], ⟨459, true, (10897/31250)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (177603/500000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (177603/500000)⟩, ⟨459, true, (10897/31250)⟩, ⟨145, true, (399243/1000000)⟩, ⟨345, true, (6917/20000)⟩, ⟨125, true, (3991/8000)⟩, ⟨124, true, (557807/1000000)⟩, ⟨245, true, (24497/50000)⟩, ⟨15, true, (177603/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [2], ⟨134, false, (600757/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨135, false, (13083/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [78, 89, 93, 99, 10, 8, 3], ⟨456, true, (205683/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [75, 29, 95, 25, 102, 36, 41], ⟨236, true, (40761/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [76, 30, 96, 26, 43, 5, 82], ⟨569, true, (37059/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [75, 15, 97, 98, 100, 8, 91], ⟨346, true, (78789/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [74, 87, 17, 20, 94, 29, 84], ⟨179, true, (72593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,5, true⟩, [74, 33, 96, 27, 36, 10, 5], ⟨356, false, (73463/125000)⟩⟩]
def state37 : List Endpoint := [⟨356, false, (73463/125000)⟩, ⟨179, true, (72593/500000)⟩, ⟨346, true, (78789/250000)⟩, ⟨569, true, (37059/200000)⟩, ⟨236, true, (40761/250000)⟩, ⟨456, true, (205683/500000)⟩, ⟨135, false, (13083/20000)⟩, ⟨134, false, (600757/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨356, false, (73463/125000)⟩, ⟨179, true, (72593/500000)⟩, ⟨346, true, (78789/250000)⟩, ⟨569, true, (37059/200000)⟩, ⟨236, true, (40761/250000)⟩, ⟨456, true, (205683/500000)⟩, ⟨135, false, (13083/20000)⟩, ⟨134, false, (600757/1000000)⟩, ⟨13, true, (177603/500000)⟩, ⟨459, true, (10897/31250)⟩, ⟨145, true, (399243/1000000)⟩, ⟨345, true, (6917/20000)⟩, ⟨125, true, (3991/8000)⟩, ⟨124, true, (557807/1000000)⟩, ⟨15, true, (177603/500000)⟩, ⟨45, true, (532373/1000000)⟩, ⟨39, true, (436131/1000000)⟩, ⟨156, true, (84603/500000)⟩, ⟨256, true, (236669/1000000)⟩, ⟨147, true, (61389/500000)⟩, ⟨47, true, (230609/1000000)⟩, ⟨379, true, (348381/1000000)⟩, ⟨49, true, (302881/500000)⟩, ⟨249, true, (151021/250000)⟩, ⟨36, true, (141143/1000000)⟩, ⟨46, true, (194537/1000000)⟩, ⟨579, true, (10169/62500)⟩, ⟨347, true, (3197/20000)⟩, ⟨139, true, (219083/1000000)⟩, ⟨359, true, (89689/200000)⟩, ⟨239, true, (16691/50000)⟩, ⟨234, true, (64199/500000)⟩, ⟨235, true, (305753/1000000)⟩, ⟨59, true, (367393/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 38, 40, 41, 42, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [40, 57, 59, 27, 70, 15], ⟨57, true, (210537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [41, 58, 60, 28, 25, 26, 70], ⟨67, true, (122649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [42, 59, 61, 29, 18, 24, 35], ⟨79, true, (17129/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [43, 60, 62, 30, 63, 13], ⟨157, true, (92083/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [42, 0, 23, 61, 47, 46, 68], ⟨279, false, (327311/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [41, 31, 60, 62, 76, 75, 21], ⟨37, true, (11367/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [42, 32, 61, 63, 55, 39], ⟨57, false, (67909/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [43, 33, 62, 64, 38, 39, 37], ⟨237, true, (205167/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (205167/1000000)⟩, ⟨57, false, (67909/200000)⟩, ⟨37, true, (11367/31250)⟩, ⟨279, false, (327311/500000)⟩, ⟨157, true, (92083/500000)⟩, ⟨79, true, (17129/40000)⟩, ⟨67, true, (122649/1000000)⟩, ⟨57, true, (210537/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [28, 7, 65], ⟨45, true, (267073/500000)⟩⟩, ⟨.polynomial 42, [78, 76, 12], ⟨59, true, (74259/200000)⟩⟩, ⟨.polynomial 70, [14, 75, 68], ⟨123, true, (87261/250000)⟩⟩, ⟨.polynomial 44, [68, 30, 7], ⟨145, true, (49993/125000)⟩⟩, ⟨.polynomial 80, [87, 34, 84, 83, 62], ⟨24, true, (164671/1000000)⟩⟩, ⟨.polynomial 47, [44, 73, 2, 24, 20], ⟨235, true, (314323/1000000)⟩⟩, ⟨.polynomial 48, [0, 75, 80, 25, 53], ⟨234, true, (130769/1000000)⟩⟩, ⟨.polynomial 72, [1, 43, 4, 44, 21], ⟨239, true, (344553/1000000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (344553/1000000)⟩, ⟨234, true, (130769/1000000)⟩, ⟨235, true, (314323/1000000)⟩, ⟨24, true, (164671/1000000)⟩, ⟨145, true, (49993/125000)⟩, ⟨123, true, (87261/250000)⟩, ⟨59, true, (74259/200000)⟩, ⟨45, true, (267073/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 84, [87, 25, 38, 27, 65], ⟨349, true, (446979/1000000)⟩⟩, ⟨.polynomial 6, [87, 74, 8, 76, 57], ⟨57, true, (26361/125000)⟩⟩, ⟨.polynomial 7, [88, 27, 8, 29, 67], ⟨359, true, (227101/500000)⟩⟩, ⟨.polynomial 81, [64, 25, 31, 30, 7], ⟨235, false, (697167/1000000)⟩⟩, ⟨.polynomial 8, [80, 77, 79, 8, 60], ⟨157, true, (36861/200000)⟩⟩, ⟨.polynomial 85, [29, 9, 35, 83, 27], ⟨14, true, (457743/1000000)⟩⟩, ⟨.polynomial 66, [84, 39, 80, 10, 28], ⟨146, true, (85729/500000)⟩⟩, ⟨.polynomial 51, [17, 80, 43, 82, 16], ⟨347, true, (16279/100000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (16279/100000)⟩, ⟨146, true, (85729/500000)⟩, ⟨14, true, (457743/1000000)⟩, ⟨157, true, (36861/200000)⟩, ⟨235, false, (697167/1000000)⟩, ⟨359, true, (227101/500000)⟩, ⟨57, true, (26361/125000)⟩, ⟨349, true, (446979/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [6, 79, 21, 81, 58], ⟨579, true, (82447/500000)⟩⟩, ⟨.polynomial 86, [9, 26, 89, 46, 20], ⟨139, true, (224897/1000000)⟩⟩, ⟨.polynomial 75, [49, 80, 90, 35, 68], ⟨149, true, (25689/125000)⟩⟩, ⟨.polynomial 87, [19, 94, 48, 100, 11, 25, 22], ⟨36, true, (28639/200000)⟩⟩, ⟨.polynomial 53, [39, 96, 16, 0, 90, 97, 34], ⟨46, true, (24963/125000)⟩⟩, ⟨.polynomial 82, [100, 94, 31, 103, 0, 18, 73], ⟨36, true, (71917/500000)⟩⟩, ⟨.polynomial 76, [41, 95, 18, 34, 92, 48, 36], ⟨246, true, (309143/1000000)⟩⟩, ⟨.polynomial 55, [44, 12, 4, 17, 95, 42, 37], ⟨249, true, (158391/250000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (158391/250000)⟩, ⟨246, true, (309143/1000000)⟩, ⟨36, true, (71917/500000)⟩, ⟨46, true, (24963/125000)⟩, ⟨36, true, (28639/200000)⟩, ⟨149, true, (25689/125000)⟩, ⟨139, true, (224897/1000000)⟩, ⟨579, true, (82447/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [23, 6, 41, 40, 22, 94, 38], ⟨49, true, (78057/125000)⟩⟩, ⟨.polynomial 19, [38, 7, 36, 95, 42, 91, 39], ⟨469, true, (158249/500000)⟩⟩, ⟨.polynomial 57, [7, 38, 98, 36, 2, 92, 78], ⟨369, true, (103439/500000)⟩⟩, ⟨.polynomial 67, [44, 29, 25, 11, 2, 94, 84], ⟨379, true, (355589/1000000)⟩⟩, ⟨.polynomial 58, [106, 55, 50, 12, 44, 93, 42], ⟨47, true, (3726/15625)⟩⟩, ⟨.polynomial 59, [23, 56, 49, 13, 26, 94, 43], ⟨247, true, (232767/1000000)⟩⟩, ⟨.polynomial 83, [50, 93, 92, 0, 102, 95, 80], ⟨147, true, (125863/1000000)⟩⟩, ⟨.polynomial 22, [26, 42, 7, 108, 111, 44, 86], ⟨256, true, (243611/1000000)⟩⟩]
def state42 : List Endpoint := [⟨256, true, (243611/1000000)⟩, ⟨147, true, (125863/1000000)⟩, ⟨247, true, (232767/1000000)⟩, ⟨47, true, (3726/15625)⟩, ⟨379, true, (355589/1000000)⟩, ⟨369, true, (103439/500000)⟩, ⟨469, true, (158249/500000)⟩, ⟨49, true, (78057/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨256, true, (243611/1000000)⟩, ⟨147, true, (125863/1000000)⟩, ⟨247, true, (232767/1000000)⟩, ⟨47, true, (3726/15625)⟩, ⟨379, true, (355589/1000000)⟩, ⟨369, true, (103439/500000)⟩, ⟨469, true, (158249/500000)⟩, ⟨49, true, (78057/125000)⟩, ⟨249, true, (158391/250000)⟩, ⟨246, true, (309143/1000000)⟩, ⟨36, true, (71917/500000)⟩, ⟨46, true, (24963/125000)⟩, ⟨149, true, (25689/125000)⟩, ⟨139, true, (224897/1000000)⟩, ⟨579, true, (82447/500000)⟩, ⟨347, true, (16279/100000)⟩, ⟨146, true, (85729/500000)⟩, ⟨14, true, (457743/1000000)⟩, ⟨157, true, (36861/200000)⟩, ⟨235, false, (697167/1000000)⟩, ⟨359, true, (227101/500000)⟩, ⟨349, true, (446979/1000000)⟩, ⟨239, true, (344553/1000000)⟩, ⟨234, true, (130769/1000000)⟩, ⟨235, true, (314323/1000000)⟩, ⟨123, true, (87261/250000)⟩, ⟨59, true, (74259/200000)⟩, ⟨45, true, (267073/500000)⟩, ⟨356, false, (73463/125000)⟩, ⟨134, false, (600757/1000000)⟩, ⟨13, true, (177603/500000)⟩, ⟨459, true, (10897/31250)⟩, ⟨124, true, (557807/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 40, 47, 48, 49, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 88, [70, 18, 17, 58, 30, 56, 29], ⟨57, true, (212871/1000000)⟩⟩, ⟨.polynomial 61, [24, 19, 33, 59, 26, 57, 30], ⟨257, true, (180503/1000000)⟩⟩, ⟨.polynomial 68, [29, 54, 33, 69, 28, 18, 48], ⟨156, true, (34779/200000)⟩⟩, ⟨.polynomial 24, [13, 69, 8], ⟨39, true, (6933/15625)⟩⟩, ⟨.polynomial 25, [7, 3, 60], ⟨45, true, (108867/200000)⟩⟩, ⟨.polynomial 27, [73, 72, 2], ⟨15, true, (71979/200000)⟩⟩, ⟨.polynomial 69, [8, 4, 62], ⟨245, true, (50627/100000)⟩⟩, ⟨.polynomial 79, [16, 71, 23], ⟨124, true, (573601/1000000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (573601/1000000)⟩, ⟨245, true, (50627/100000)⟩, ⟨15, true, (71979/200000)⟩, ⟨45, true, (108867/200000)⟩, ⟨39, true, (6933/15625)⟩, ⟨156, true, (34779/200000)⟩, ⟨257, true, (180503/1000000)⟩, ⟨57, true, (212871/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [8, 72, 5], ⟨125, true, (255253/500000)⟩⟩, ⟨.polynomial 31, [24, 67, 65], ⟨345, true, (34879/100000)⟩⟩, ⟨.polynomial 32, [66, 11, 28], ⟨145, true, (12599/31250)⟩⟩, ⟨.polynomial 33, [67, 65, 25], ⟨459, true, (175447/500000)⟩⟩, ⟨.polynomial 89, [32, 40], ⟨569, true, (193267/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (71979/200000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (18651/31250)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (65121/100000)⟩⟩]
def state44 : List Endpoint := [⟨135, false, (65121/100000)⟩, ⟨134, false, (18651/31250)⟩, ⟨13, true, (71979/200000)⟩, ⟨569, true, (193267/1000000)⟩, ⟨459, true, (175447/500000)⟩, ⟨145, true, (12599/31250)⟩, ⟨345, true, (34879/100000)⟩, ⟨125, true, (255253/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [67, 78, 82, 88, 11, 9, 4], ⟨456, true, (52271/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 33, 84, 28, 91, 40, 42], ⟨236, true, (165761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,4, false⟩, [63, 5, 84, 86, 88, 8, 39], ⟨346, true, (316153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [63, 75, 17, 21, 82, 31, 72], ⟨179, true, (73751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,5, true⟩, [63, 36, 84, 29, 39, 10, 4], ⟨356, false, (569293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [60, 77, 79, 36, 90, 16], ⟨57, true, (106453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [61, 78, 80, 37, 32, 33, 90], ⟨67, true, (24841/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [62, 79, 81, 38, 82, 12], ⟨157, true, (184943/1000000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (184943/1000000)⟩, ⟨67, true, (24841/200000)⟩, ⟨57, true, (106453/500000)⟩, ⟨356, false, (569293/1000000)⟩, ⟨179, true, (73751/500000)⟩, ⟨346, true, (316153/1000000)⟩, ⟨236, true, (165761/1000000)⟩, ⟨456, true, (52271/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 80, 82, 39, 29, 30, 11], ⟨679, true, (220373/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [62, 1, 26, 81, 67, 66, 88], ⟨279, false, (326953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [61, 40, 80, 82, 96, 95, 22], ⟨37, true, (22829/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [62, 41, 81, 83, 75, 53], ⟨57, false, (169381/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [63, 42, 82, 84, 51, 52, 50], ⟨237, true, (105229/500000)⟩⟩, ⟨.polynomial 39, [32, 7, 85], ⟨45, true, (54437/100000)⟩⟩, ⟨.polynomial 42, [98, 96, 17], ⟨59, true, (379267/1000000)⟩⟩, ⟨.polynomial 43, [8, 97, 6], ⟨79, true, (218789/500000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (218789/500000)⟩, ⟨59, true, (379267/1000000)⟩, ⟨45, true, (54437/100000)⟩, ⟨237, true, (105229/500000)⟩, ⟨57, false, (169381/500000)⟩, ⟨37, true, (22829/62500)⟩, ⟨279, false, (326953/500000)⟩, ⟨679, true, (220373/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨79, true, (218789/500000)⟩, ⟨59, true, (379267/1000000)⟩, ⟨45, true, (54437/100000)⟩, ⟨237, true, (105229/500000)⟩, ⟨57, false, (169381/500000)⟩, ⟨37, true, (22829/62500)⟩, ⟨279, false, (326953/500000)⟩, ⟨157, true, (184943/1000000)⟩, ⟨67, true, (24841/200000)⟩, ⟨356, false, (569293/1000000)⟩, ⟨179, true, (73751/500000)⟩, ⟨346, true, (316153/1000000)⟩, ⟨236, true, (165761/1000000)⟩, ⟨456, true, (52271/125000)⟩, ⟨135, false, (65121/100000)⟩, ⟨134, false, (18651/31250)⟩, ⟨13, true, (71979/200000)⟩, ⟨569, true, (193267/1000000)⟩, ⟨459, true, (175447/500000)⟩, ⟨345, true, (34879/100000)⟩, ⟨125, true, (255253/500000)⟩, ⟨124, true, (573601/1000000)⟩, ⟨15, true, (71979/200000)⟩, ⟨156, true, (34779/200000)⟩, ⟨256, true, (243611/1000000)⟩, ⟨147, true, (125863/1000000)⟩, ⟨47, true, (3726/15625)⟩, ⟨379, true, (355589/1000000)⟩, ⟨49, true, (78057/125000)⟩, ⟨249, true, (158391/250000)⟩, ⟨139, true, (224897/1000000)⟩, ⟨359, true, (227101/500000)⟩, ⟨234, true, (130769/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨259, false, (746759/1000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 29, 32, 33, 35, 36, 39, 40, 45, 52, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [12, 64, 57], ⟨123, true, (351761/1000000)⟩⟩, ⟨.polynomial 44, [57, 26, 8], ⟨145, true, (201903/500000)⟩⟩, ⟨.polynomial 80, [76, 30, 73, 72, 51], ⟨24, true, (2606/15625)⟩⟩, ⟨.polynomial 47, [35, 62, 2, 22, 18], ⟨235, true, (64361/200000)⟩⟩, ⟨.polynomial 48, [0, 64, 69, 23, 42], ⟨234, true, (132833/1000000)⟩⟩, ⟨.polynomial 72, [1, 35, 4, 36, 19], ⟨239, true, (1114/3125)⟩⟩, ⟨.polynomial 84, [76, 24, 34, 25, 54], ⟨349, true, (45991/100000)⟩⟩, ⟨.polynomial 6, [76, 63, 9, 65, 46], ⟨57, true, (212913/1000000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (212913/1000000)⟩, ⟨349, true, (45991/100000)⟩, ⟨239, true, (1114/3125)⟩, ⟨234, true, (132833/1000000)⟩, ⟨235, true, (64361/200000)⟩, ⟨24, true, (2606/15625)⟩, ⟨145, true, (201903/500000)⟩, ⟨123, true, (351761/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [77, 26, 9, 27, 56], ⟨359, true, (230749/500000)⟩⟩, ⟨.polynomial 81, [53, 23, 29, 28, 7], ⟨235, false, (671797/1000000)⟩⟩, ⟨.polynomial 8, [69, 66, 68, 8, 49], ⟨157, true, (18507/100000)⟩⟩, ⟨.polynomial 85, [27, 9, 33, 72, 25], ⟨14, true, (234007/500000)⟩⟩, ⟨.polynomial 66, [73, 35, 69, 10, 26], ⟨146, true, (87987/500000)⟩⟩, ⟨.polynomial 51, [18, 69, 39, 71, 17], ⟨347, true, (8287/50000)⟩⟩, ⟨.polynomial 52, [6, 68, 14, 70, 47], ⟨579, true, (167829/1000000)⟩⟩, ⟨.polynomial 86, [9, 25, 78, 42, 21], ⟨139, true, (232129/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (232129/1000000)⟩, ⟨579, true, (167829/1000000)⟩, ⟨347, true, (8287/50000)⟩, ⟨146, true, (87987/500000)⟩, ⟨14, true, (234007/500000)⟩, ⟨157, true, (18507/100000)⟩, ⟨235, false, (671797/1000000)⟩, ⟨359, true, (230749/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 75, [45, 69, 79, 34, 57], ⟨149, true, (210001/1000000)⟩⟩, ⟨.polynomial 87, [20, 83, 44, 89, 11, 25, 23], ⟨36, true, (29643/200000)⟩⟩, ⟨.polynomial 53, [37, 85, 16, 0, 79, 86, 32], ⟨46, true, (51247/250000)⟩⟩, ⟨.polynomial 76, [38, 83, 17, 31, 80, 43, 33], ⟨246, true, (318333/1000000)⟩⟩, ⟨.polynomial 77, [34, 62, 39, 83, 18, 14, 81], ⟨259, false, (742977/1000000)⟩⟩, ⟨.polynomial 55, [42, 12, 4, 17, 84, 40, 35], ⟨249, true, (329853/500000)⟩⟩, ⟨.polynomial 56, [24, 6, 40, 38, 23, 83, 36], ⟨49, true, (161499/250000)⟩⟩, ⟨.polynomial 19, [36, 7, 40, 84, 41, 80, 37], ⟨469, true, (10333/31250)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (10333/31250)⟩, ⟨49, true, (161499/250000)⟩, ⟨249, true, (329853/500000)⟩, ⟨259, false, (742977/1000000)⟩, ⟨246, true, (318333/1000000)⟩, ⟨46, true, (51247/250000)⟩, ⟨36, true, (29643/200000)⟩, ⟨149, true, (210001/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [7, 36, 87, 35, 2, 81, 67], ⟨369, true, (211479/1000000)⟩⟩, ⟨.polynomial 67, [43, 30, 26, 11, 2, 83, 73], ⟨379, true, (181961/500000)⟩⟩, ⟨.polynomial 58, [95, 51, 48, 12, 42, 82, 40], ⟨47, true, (122763/500000)⟩⟩, ⟨.polynomial 59, [23, 52, 47, 13, 26, 83, 41], ⟨247, true, (242361/1000000)⟩⟩, ⟨.polynomial 83, [48, 82, 81, 0, 91, 84, 7], ⟨147, true, (3229/25000)⟩⟩, ⟨.polynomial 22, [26, 46, 7, 97, 100, 42, 75], ⟨256, true, (62707/250000)⟩⟩, ⟨.polynomial 88, [100, 19, 18, 88, 46, 86, 45], ⟨57, true, (43393/200000)⟩⟩, ⟨.polynomial 61, [26, 20, 52, 89, 30, 87, 46], ⟨257, true, (92691/500000)⟩⟩]
def state50 : List Endpoint := [⟨257, true, (92691/500000)⟩, ⟨57, true, (43393/200000)⟩, ⟨256, true, (62707/250000)⟩, ⟨147, true, (3229/25000)⟩, ⟨247, true, (242361/1000000)⟩, ⟨47, true, (122763/500000)⟩, ⟨379, true, (181961/500000)⟩, ⟨369, true, (211479/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨257, true, (92691/500000)⟩, ⟨57, true, (43393/200000)⟩, ⟨256, true, (62707/250000)⟩, ⟨147, true, (3229/25000)⟩, ⟨247, true, (242361/1000000)⟩, ⟨47, true, (122763/500000)⟩, ⟨379, true, (181961/500000)⟩, ⟨369, true, (211479/1000000)⟩, ⟨469, true, (10333/31250)⟩, ⟨49, true, (161499/250000)⟩, ⟨249, true, (329853/500000)⟩, ⟨259, false, (742977/1000000)⟩, ⟨246, true, (318333/1000000)⟩, ⟨46, true, (51247/250000)⟩, ⟨36, true, (29643/200000)⟩, ⟨149, true, (210001/1000000)⟩, ⟨139, true, (232129/1000000)⟩, ⟨579, true, (167829/1000000)⟩, ⟨347, true, (8287/50000)⟩, ⟨146, true, (87987/500000)⟩, ⟨157, true, (18507/100000)⟩, ⟨235, false, (671797/1000000)⟩, ⟨359, true, (230749/500000)⟩, ⟨349, true, (45991/100000)⟩, ⟨239, true, (1114/3125)⟩, ⟨234, true, (132833/1000000)⟩, ⟨235, true, (64361/200000)⟩, ⟨123, true, (351761/1000000)⟩, ⟨59, true, (379267/1000000)⟩, ⟨45, true, (54437/100000)⟩, ⟨356, false, (569293/1000000)⟩, ⟨459, true, (175447/500000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨124, false, (217951255727/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 31, 33, 34, 41, 50, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 68, [29, 50, 31, 65, 28, 19, 44], ⟨156, true, (89473/500000)⟩⟩, ⟨.polynomial 24, [15, 65, 8], ⟨39, true, (226347/500000)⟩⟩, ⟨.polynomial 25, [7, 3, 56], ⟨45, true, (555491/1000000)⟩⟩, ⟨.polynomial 27, [69, 68, 2], ⟨15, true, (182473/500000)⟩⟩, ⟨.polynomial 69, [8, 4, 58], ⟨245, true, (520743/1000000)⟩⟩, ⟨.polynomial 79, [17, 67, 24], ⟨124, true, (587307/1000000)⟩⟩, ⟨.polynomial 30, [8, 68, 5], ⟨125, true, (261387/500000)⟩⟩, ⟨.polynomial 31, [25, 63, 61], ⟨345, true, (17587/50000)⟩⟩]
def state51 : List Endpoint := [⟨345, true, (17587/50000)⟩, ⟨125, true, (261387/500000)⟩, ⟨124, true, (587307/1000000)⟩, ⟨245, true, (520743/1000000)⟩, ⟨15, true, (182473/500000)⟩, ⟨45, true, (555491/1000000)⟩, ⟨39, true, (226347/500000)⟩, ⟨156, true, (89473/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 32, [62, 11, 28], ⟨145, true, (40723/100000)⟩⟩, ⟨.polynomial 33, [63, 61, 26], ⟨459, true, (353829/1000000)⟩⟩, ⟨.polynomial 89, [32, 40], ⟨569, true, (204677/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (182473/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (59277/100000)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (32413/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [63, 74, 78, 84, 11, 9, 4], ⟨456, true, (212457/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 75, 79, 85, 16, 15, 32], ⟨567, true, (18069/100000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (18069/100000)⟩, ⟨456, true, (212457/500000)⟩, ⟨135, false, (32413/50000)⟩, ⟨134, false, (59277/100000)⟩, ⟨13, true, (182473/500000)⟩, ⟨569, true, (204677/1000000)⟩, ⟨459, true, (353829/1000000)⟩, ⟨145, true, (40723/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [61, 35, 81, 29, 88, 41, 43], ⟨236, true, (2107/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,4, false⟩, [60, 6, 81, 83, 85, 9, 40], ⟨346, true, (318411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 72, 18, 22, 79, 33, 69], ⟨179, true, (2336/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,5, true⟩, [60, 38, 81, 31, 40, 11, 5], ⟨356, false, (554017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [58, 74, 76, 38, 34, 33, 86], ⟨67, true, (3153/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [59, 75, 77, 39, 78, 12], ⟨157, true, (46437/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [60, 76, 78, 40, 29, 30, 11], ⟨679, true, (115489/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [59, 1, 26, 77, 63, 34, 84], ⟨279, false, (81533/125000)⟩⟩]
def state53 : List Endpoint := [⟨279, false, (81533/125000)⟩, ⟨679, true, (115489/500000)⟩, ⟨157, true, (46437/250000)⟩, ⟨67, true, (3153/25000)⟩, ⟨356, false, (554017/1000000)⟩, ⟨179, true, (2336/15625)⟩, ⟨346, true, (318411/1000000)⟩, ⟨236, true, (2107/12500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [58, 41, 76, 78, 92, 91, 22], ⟨37, true, (183533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [59, 42, 77, 79, 71, 53], ⟨57, false, (84291/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [60, 43, 78, 80, 51, 52, 50], ⟨237, true, (215587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,6, true⟩, [61, 44, 79, 81, 12, 35], ⟨467, true, (9471/62500)⟩⟩, ⟨.polynomial 42, [94, 92, 17], ⟨59, true, (390677/1000000)⟩⟩, ⟨.polynomial 43, [8, 93, 6], ⟨79, true, (225049/500000)⟩⟩, ⟨.polynomial 70, [13, 92, 85], ⟨123, true, (1108/3125)⟩⟩, ⟨.polynomial 44, [85, 34, 9], ⟨145, true, (101977/250000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (101977/250000)⟩, ⟨123, true, (1108/3125)⟩, ⟨79, true, (225049/500000)⟩, ⟨59, true, (390677/1000000)⟩, ⟨467, true, (9471/62500)⟩, ⟨237, true, (215587/1000000)⟩, ⟨57, false, (84291/250000)⟩, ⟨37, true, (183533/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [86, 4, 16], ⟨456, true, (212613/500000)⟩⟩, ⟨.polynomial 80, [105, 42, 102, 101, 80], ⟨24, true, (169219/1000000)⟩⟩, ⟨.polynomial 47, [59, 91, 3, 26, 21], ⟨235, true, (329269/1000000)⟩⟩, ⟨.polynomial 48, [0, 93, 98, 27, 72], ⟨234, true, (8431/62500)⟩⟩, ⟨.polynomial 72, [1, 52, 5, 58, 22], ⟨239, true, (92579/250000)⟩⟩, ⟨.polynomial 84, [105, 27, 46, 29, 83], ⟨349, true, (474767/1000000)⟩⟩, ⟨.polynomial 7, [105, 28, 9, 30, 84], ⟨359, true, (58899/125000)⟩⟩, ⟨.polynomial 81, [81, 25, 32, 31, 7], ⟨235, false, (645781/1000000)⟩⟩]
def state55 : List Endpoint := [⟨235, false, (645781/1000000)⟩, ⟨359, true, (58899/125000)⟩, ⟨349, true, (474767/1000000)⟩, ⟨239, true, (92579/250000)⟩, ⟨234, true, (8431/62500)⟩, ⟨235, true, (329269/1000000)⟩, ⟨24, true, (169219/1000000)⟩, ⟨456, true, (212613/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨235, false, (645781/1000000)⟩, ⟨359, true, (58899/125000)⟩, ⟨349, true, (474767/1000000)⟩, ⟨239, true, (92579/250000)⟩, ⟨234, true, (8431/62500)⟩, ⟨235, true, (329269/1000000)⟩, ⟨24, true, (169219/1000000)⟩, ⟨456, true, (212613/500000)⟩, ⟨145, true, (101977/250000)⟩, ⟨123, true, (1108/3125)⟩, ⟨79, true, (225049/500000)⟩, ⟨59, true, (390677/1000000)⟩, ⟨237, true, (215587/1000000)⟩, ⟨57, false, (84291/250000)⟩, ⟨37, true, (183533/500000)⟩, ⟨279, false, (81533/125000)⟩, ⟨67, true, (3153/25000)⟩, ⟨356, false, (554017/1000000)⟩, ⟨179, true, (2336/15625)⟩, ⟨346, true, (318411/1000000)⟩, ⟨236, true, (2107/12500)⟩, ⟨135, false, (32413/50000)⟩, ⟨134, false, (59277/100000)⟩, ⟨13, true, (182473/500000)⟩, ⟨569, true, (204677/1000000)⟩, ⟨459, true, (353829/1000000)⟩, ⟨345, true, (17587/50000)⟩, ⟨125, true, (261387/500000)⟩, ⟨124, true, (587307/1000000)⟩, ⟨245, true, (520743/1000000)⟩, ⟨15, true, (182473/500000)⟩, ⟨45, true, (555491/1000000)⟩, ⟨156, true, (89473/500000)⟩, ⟨57, true, (43393/200000)⟩, ⟨256, true, (62707/250000)⟩, ⟨147, true, (3229/25000)⟩, ⟨47, true, (122763/500000)⟩, ⟨379, true, (181961/500000)⟩, ⟨249, true, (329853/500000)⟩, ⟨259, false, (742977/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 8, [63, 60, 62, 8, 46], ⟨157, true, (92941/500000)⟩⟩, ⟨.polynomial 85, [24, 9, 31, 66, 22], ⟨14, true, (479051/1000000)⟩⟩, ⟨.polynomial 66, [67, 34, 63, 10, 23], ⟨146, true, (36163/200000)⟩⟩, ⟨.polynomial 51, [17, 63, 39, 65, 16], ⟨347, true, (168971/1000000)⟩⟩, ⟨.polynomial 52, [37, 62, 14, 64, 44], ⟨579, true, (34421/200000)⟩⟩, ⟨.polynomial 86, [8, 23, 72, 42, 20], ⟨139, true, (240543/1000000)⟩⟩, ⟨.polynomial 75, [44, 63, 73, 31, 45], ⟨149, true, (43089/200000)⟩⟩, ⟨.polynomial 87, [19, 77, 44, 83, 10, 23, 22], ⟨36, true, (154229/1000000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (154229/1000000)⟩, ⟨149, true, (43089/200000)⟩, ⟨139, true, (240543/1000000)⟩, ⟨579, true, (34421/200000)⟩, ⟨347, true, (168971/1000000)⟩, ⟨146, true, (36163/200000)⟩, ⟨14, true, (479051/1000000)⟩, ⟨157, true, (92941/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [34, 79, 16, 0, 73, 80, 29], ⟨46, true, (105533/500000)⟩⟩, ⟨.polynomial 76, [35, 77, 17, 29, 74, 43, 30], ⟨246, true, (327947/1000000)⟩⟩, ⟨.polynomial 55, [58, 31, 3, 15, 77, 36, 11], ⟨124, false, (846301/1000000)⟩⟩, ⟨.polynomial 55, [39, 12, 4, 16, 78, 37, 32], ⟨249, true, (687701/1000000)⟩⟩, ⟨.polynomial 56, [62, 33, 43, 6, 37, 35, 77], ⟨59, false, (158367/250000)⟩⟩, ⟨.polynomial 56, [44, 7, 38, 36, 24, 78, 34], ⟨49, true, (84039/125000)⟩⟩, ⟨.polynomial 90, [62, 35, 43, 8, 39, 23, 79], ⟨259, false, (357903/500000)⟩⟩, ⟨.polynomial 19, [22, 9, 39, 80, 40, 76, 36], ⟨469, true, (174213/500000)⟩⟩]
def state57 : List Endpoint := [⟨469, true, (174213/500000)⟩, ⟨259, false, (357903/500000)⟩, ⟨49, true, (84039/125000)⟩, ⟨59, false, (158367/250000)⟩, ⟨249, true, (687701/1000000)⟩, ⟨124, false, (846301/1000000)⟩, ⟨246, true, (327947/1000000)⟩, ⟨46, true, (105533/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [9, 36, 83, 35, 4, 77, 5], ⟨369, true, (55863/250000)⟩⟩, ⟨.polynomial 67, [42, 31, 28, 13, 3, 79, 69], ⟨379, true, (93629/250000)⟩⟩, ⟨.polynomial 58, [91, 53, 48, 14, 41, 78, 39], ⟨47, true, (253177/1000000)⟩⟩, ⟨.polynomial 59, [24, 54, 46, 15, 28, 79, 40], ⟨247, true, (63183/250000)⟩⟩, ⟨.polynomial 83, [47, 78, 77, 0, 87, 80, 5], ⟨147, true, (27401/200000)⟩⟩, ⟨.polynomial 91, [42, 69, 26, 14, 30, 46, 23], ⟨125, false, (195597/250000)⟩⟩, ⟨.polynomial 22, [28, 46, 10, 94, 97, 29, 72], ⟨256, true, (64787/250000)⟩⟩, ⟨.polynomial 88, [97, 22, 21, 85, 46, 83, 45], ⟨57, true, (44273/200000)⟩⟩]
def state58 : List Endpoint := [⟨57, true, (44273/200000)⟩, ⟨256, true, (64787/250000)⟩, ⟨125, false, (195597/250000)⟩, ⟨147, true, (27401/200000)⟩, ⟨247, true, (63183/250000)⟩, ⟨47, true, (253177/1000000)⟩, ⟨379, true, (93629/250000)⟩, ⟨369, true, (55863/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [28, 23, 52, 86, 33, 84, 46], ⟨257, true, (19007/100000)⟩⟩, ⟨.polynomial 92, [53, 20, 18, 0, 92, 85, 73], ⟨157, true, (95881/500000)⟩⟩, ⟨.polynomial 68, [57, 82, 51, 97, 37, 23, 76], ⟨156, true, (185157/1000000)⟩⟩, ⟨.polynomial 24, [19, 97, 10], ⟨39, true, (470681/1000000)⟩⟩, ⟨.polynomial 25, [9, 4, 88], ⟨45, true, (283771/500000)⟩⟩, ⟨.polynomial 93, [20, 100, 26], ⟨14, true, (484881/1000000)⟩⟩, ⟨.polynomial 26, [21, 80, 100], ⟨469, false, (534177/1000000)⟩⟩, ⟨.polynomial 27, [103, 102, 4], ⟨15, true, (371157/1000000)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (371157/1000000)⟩, ⟨469, false, (534177/1000000)⟩, ⟨14, true, (484881/1000000)⟩, ⟨45, true, (283771/500000)⟩, ⟨39, true, (470681/1000000)⟩, ⟨156, true, (185157/1000000)⟩, ⟨157, true, (95881/500000)⟩, ⟨257, true, (19007/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨15, true, (371157/1000000)⟩, ⟨469, false, (534177/1000000)⟩, ⟨14, true, (484881/1000000)⟩, ⟨45, true, (283771/500000)⟩, ⟨39, true, (470681/1000000)⟩, ⟨156, true, (185157/1000000)⟩, ⟨157, true, (95881/500000)⟩, ⟨257, true, (19007/100000)⟩, ⟨57, true, (44273/200000)⟩, ⟨256, true, (64787/250000)⟩, ⟨125, false, (195597/250000)⟩, ⟨147, true, (27401/200000)⟩, ⟨247, true, (63183/250000)⟩, ⟨47, true, (253177/1000000)⟩, ⟨379, true, (93629/250000)⟩, ⟨369, true, (55863/250000)⟩, ⟨469, true, (174213/500000)⟩, ⟨259, false, (357903/500000)⟩, ⟨49, true, (84039/125000)⟩, ⟨59, false, (158367/250000)⟩, ⟨249, true, (687701/1000000)⟩, ⟨124, false, (846301/1000000)⟩, ⟨246, true, (327947/1000000)⟩, ⟨46, true, (105533/500000)⟩, ⟨36, true, (154229/1000000)⟩, ⟨139, true, (240543/1000000)⟩, ⟨579, true, (34421/200000)⟩, ⟨347, true, (168971/1000000)⟩, ⟨146, true, (36163/200000)⟩, ⟨235, false, (645781/1000000)⟩, ⟨359, true, (58899/125000)⟩, ⟨349, true, (474767/1000000)⟩, ⟨239, true, (92579/250000)⟩, ⟨234, true, (8431/62500)⟩, ⟨235, true, (329269/1000000)⟩, ⟨123, true, (1108/3125)⟩, ⟨59, true, (390677/1000000)⟩, ⟨356, false, (554017/1000000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨345, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨14, false, (751023/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 41, 43, 49, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [12, 7, 58], ⟨245, true, (267901/500000)⟩⟩, ⟨.polynomial 79, [23, 67, 29], ⟨124, true, (300881/500000)⟩⟩, ⟨.polynomial 30, [11, 68, 7], ⟨125, true, (107461/200000)⟩⟩, ⟨.polynomial 31, [30, 63, 61], ⟨345, true, (354971/1000000)⟩⟩, ⟨.polynomial 32, [62, 15, 10], ⟨145, true, (421767/1000000)⟩⟩, ⟨.polynomial 33, [63, 61, 31], ⟨459, true, (71621/200000)⟩⟩, ⟨.polynomial 89, [36, 43], ⟨569, true, (54003/250000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (371157/1000000)⟩⟩]
def state60 : List Endpoint := [⟨13, true, (371157/1000000)⟩, ⟨569, true, (54003/250000)⟩, ⟨459, true, (71621/200000)⟩, ⟨145, true, (421767/1000000)⟩, ⟨345, true, (354971/1000000)⟩, ⟨125, true, (107461/200000)⟩, ⟨124, true, (300881/500000)⟩, ⟨245, true, (267901/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [3], ⟨134, false, (578233/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (645029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 74, 78, 84, 18, 17, 36], ⟨567, true, (18507/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [63, 70, 80, 35, 24, 38, 22], ⟨467, true, (158063/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [62, 70, 20, 25, 4, 3, 2], ⟨137, false, (121659/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 41, 82, 36, 89, 46, 48], ⟨236, true, (10731/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,4, false⟩, [33, 7, 82, 84, 86, 10, 45], ⟨346, true, (40273/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,5, true⟩, [36, 43, 81, 37, 44, 11, 5], ⟨356, false, (535517/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, false, (535517/1000000)⟩, ⟨346, true, (40273/125000)⟩, ⟨236, true, (10731/62500)⟩, ⟨137, false, (121659/250000)⟩, ⟨467, true, (158063/1000000)⟩, ⟨567, true, (18507/100000)⟩, ⟨135, false, (645029/1000000)⟩, ⟨134, false, (578233/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [60, 74, 76, 43, 40, 39, 86], ⟨67, true, (25703/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [61, 75, 77, 44, 32, 33, 10], ⟨679, true, (121857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [60, 24, 29, 76, 64, 35, 83], ⟨279, false, (160927/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [59, 45, 75, 77, 91, 90, 23], ⟨37, true, (370673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [60, 46, 76, 78, 70, 56], ⟨57, false, (2679/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,9, false⟩, [61, 47, 77, 79, 69, 40], ⟨79, false, (9829/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [62, 48, 78, 80, 55, 56, 54], ⟨237, true, (110547/500000)⟩⟩, ⟨.polynomial 42, [93, 91, 16], ⟨59, true, (100503/250000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (100503/250000)⟩, ⟨237, true, (110547/500000)⟩, ⟨79, false, (9829/15625)⟩, ⟨57, false, (2679/8000)⟩, ⟨37, true, (370673/1000000)⟩, ⟨279, false, (160927/250000)⟩, ⟨679, true, (121857/500000)⟩, ⟨67, true, (25703/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 43, [7, 92, 6], ⟨79, true, (465229/1000000)⟩⟩, ⟨.polynomial 70, [11, 91, 84], ⟨123, true, (5589/15625)⟩⟩, ⟨.polynomial 63, [84, 14, 15], ⟨456, true, (436133/1000000)⟩⟩, ⟨.polynomial 80, [103, 45, 100, 99, 78], ⟨24, true, (86097/500000)⟩⟩, ⟨.polynomial 64, [0, 4, 101, 31, 76], ⟨25, true, (135741/500000)⟩⟩, ⟨.polynomial 47, [62, 90, 3, 25, 20], ⟨235, true, (171673/500000)⟩⟩, ⟨.polynomial 48, [0, 92, 97, 26, 73], ⟨234, true, (34581/250000)⟩⟩, ⟨.polynomial 72, [1, 56, 5, 61, 21], ⟨239, true, (77867/200000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (77867/200000)⟩, ⟨234, true, (34581/250000)⟩, ⟨235, true, (171673/500000)⟩, ⟨25, true, (135741/500000)⟩, ⟨24, true, (86097/500000)⟩, ⟨456, true, (436133/1000000)⟩, ⟨123, true, (5589/15625)⟩, ⟨79, true, (465229/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨239, true, (77867/200000)⟩, ⟨234, true, (34581/250000)⟩, ⟨235, true, (171673/500000)⟩, ⟨25, true, (135741/500000)⟩, ⟨24, true, (86097/500000)⟩, ⟨456, true, (436133/1000000)⟩, ⟨123, true, (5589/15625)⟩, ⟨79, true, (465229/1000000)⟩, ⟨59, true, (100503/250000)⟩, ⟨237, true, (110547/500000)⟩, ⟨79, false, (9829/15625)⟩, ⟨57, false, (2679/8000)⟩, ⟨37, true, (370673/1000000)⟩, ⟨279, false, (160927/250000)⟩, ⟨67, true, (25703/200000)⟩, ⟨356, false, (535517/1000000)⟩, ⟨346, true, (40273/125000)⟩, ⟨137, false, (121659/250000)⟩, ⟨135, false, (645029/1000000)⟩, ⟨134, false, (578233/1000000)⟩, ⟨13, true, (371157/1000000)⟩, ⟨569, true, (54003/250000)⟩, ⟨459, true, (71621/200000)⟩, ⟨145, true, (421767/1000000)⟩, ⟨345, true, (354971/1000000)⟩, ⟨125, true, (107461/200000)⟩, ⟨124, true, (300881/500000)⟩, ⟨245, true, (267901/500000)⟩, ⟨15, true, (371157/1000000)⟩, ⟨469, false, (534177/1000000)⟩, ⟨14, true, (484881/1000000)⟩, ⟨45, true, (283771/500000)⟩, ⟨39, true, (470681/1000000)⟩, ⟨157, true, (95881/500000)⟩, ⟨57, true, (44273/200000)⟩, ⟨125, false, (195597/250000)⟩, ⟨147, true, (27401/200000)⟩, ⟨47, true, (253177/1000000)⟩, ⟨379, true, (93629/250000)⟩, ⟨259, false, (357903/500000)⟩, ⟨49, true, (84039/125000)⟩, ⟨249, true, (687701/1000000)⟩, ⟨246, true, (327947/1000000)⟩, ⟨46, true, (105533/500000)⟩, ⟨47, false, (180229/500000)⟩, ⟨347, false, (567/2000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 42, 43, 45, 46, 49, 50, 52, 54, 55, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 84, [73, 22, 40, 24, 54], ⟨349, true, (15409/31250)⟩⟩, ⟨.polynomial 94, [74, 60, 38, 64, 46], ⟨48, true, (22013/125000)⟩⟩, ⟨.polynomial 95, [32, 61, 0, 38, 46], ⟨148, true, (48009/250000)⟩⟩, ⟨.polynomial 96, [4, 0, 29, 66, 22], ⟨248, true, (71361/500000)⟩⟩, ⟨.polynomial 97, [7, 26, 12, 31, 58], ⟨259, true, (453069/1000000)⟩⟩, ⟨.polynomial 98, [59, 23, 77, 28, 29], ⟨15, false, (124699/200000)⟩⟩, ⟨.polynomial 7, [78, 28, 14, 30, 60], ⟨359, true, (482141/1000000)⟩⟩, ⟨.polynomial 81, [59, 25, 32, 31, 30], ⟨235, false, (3769/6250)⟩⟩]
def state64 : List Endpoint := [⟨235, false, (3769/6250)⟩, ⟨359, true, (482141/1000000)⟩, ⟨15, false, (124699/200000)⟩, ⟨259, true, (453069/1000000)⟩, ⟨248, true, (71361/500000)⟩, ⟨148, true, (48009/250000)⟩, ⟨48, true, (22013/125000)⟩, ⟨349, true, (15409/31250)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 85, [28, 31, 36, 72, 26], ⟨14, true, (497619/1000000)⟩⟩, ⟨.polynomial 74, [15, 32, 34, 73, 27], ⟨124, true, (75367/125000)⟩⟩, ⟨.polynomial 12, [0, 67, 76, 33, 45], ⟨149, true, (222071/1000000)⟩⟩, ⟨.polynomial 99, [54, 76, 80, 53, 40], ⟨26, true, (93841/1000000)⟩⟩, ⟨.polynomial 51, [24, 72, 49, 74, 23], ⟨347, true, (43313/250000)⟩⟩, ⟨.polynomial 52, [47, 71, 20, 73, 57], ⟨579, true, (22143/125000)⟩⟩, ⟨.polynomial 100, [14, 3, 80, 13, 65], ⟨139, true, (255757/1000000)⟩⟩, ⟨.polynomial 75, [56, 72, 81, 37, 54], ⟨149, true, (228927/1000000)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (228927/1000000)⟩, ⟨139, true, (255757/1000000)⟩, ⟨579, true, (22143/125000)⟩, ⟨347, true, (43313/250000)⟩, ⟨26, true, (93841/1000000)⟩, ⟨149, true, (222071/1000000)⟩, ⟨124, true, (75367/125000)⟩, ⟨14, true, (497619/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 13, [22, 87, 77, 19, 83, 88, 10], ⟨236, true, (10811/62500)⟩⟩, ⟨.polynomial 87, [26, 86, 55, 5, 17, 31, 30], ⟨36, true, (16427/100000)⟩⟩, ⟨.polynomial 53, [42, 88, 41, 0, 82, 89, 36], ⟨46, true, (55617/250000)⟩⟩, ⟨.polynomial 101, [50, 84, 41, 7, 27, 61, 72], ⟨256, true, (16271/62500)⟩⟩, ⟨.polynomial 76, [44, 87, 43, 3, 84, 0, 38], ⟨246, true, (42887/125000)⟩⟩, ⟨.polynomial 77, [39, 72, 45, 87, 85, 16, 44], ⟨239, false, (628903/1000000)⟩⟩, ⟨.polynomial 55, [73, 40, 6, 24, 88, 46, 15], ⟨124, false, (803451/1000000)⟩⟩, ⟨.polynomial 55, [13, 16, 7, 25, 89, 47, 41], ⟨249, true, (726073/1000000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (726073/1000000)⟩, ⟨124, false, (803451/1000000)⟩, ⟨239, false, (628903/1000000)⟩, ⟨246, true, (42887/125000)⟩, ⟨256, true, (16271/62500)⟩, ⟨46, true, (55617/250000)⟩, ⟨36, true, (16427/100000)⟩, ⟨236, true, (10811/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [77, 42, 55, 9, 46, 44, 88], ⟨59, false, (29639/50000)⟩⟩, ⟨.polynomial 56, [56, 10, 47, 45, 33, 89, 43], ⟨49, true, (707213/1000000)⟩⟩, ⟨.polynomial 56, [57, 11, 48, 46, 34, 90, 79], ⟨135, true, (272101/500000)⟩⟩, ⟨.polynomial 90, [78, 45, 54, 12, 49, 33, 91], ⟨259, false, (338443/500000)⟩⟩, ⟨.polynomial 19, [33, 13, 49, 92, 50, 89, 46], ⟨469, true, (5827/15625)⟩⟩, ⟨.polynomial 57, [13, 12, 95, 45, 5, 90, 6], ⟨369, true, (30651/125000)⟩⟩, ⟨.polynomial 102, [84, 47, 58, 17, 21, 92, 53], ⟨37, false, (33371/62500)⟩⟩, ⟨.polynomial 67, [53, 43, 39, 18, 5, 93, 85], ⟨379, true, (388637/1000000)⟩⟩]
def state67 : List Endpoint := [⟨379, true, (388637/1000000)⟩, ⟨37, false, (33371/62500)⟩, ⟨369, true, (30651/125000)⟩, ⟨469, true, (5827/15625)⟩, ⟨259, false, (338443/500000)⟩, ⟨135, true, (272101/500000)⟩, ⟨49, true, (707213/1000000)⟩, ⟨59, false, (29639/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨379, true, (388637/1000000)⟩, ⟨37, false, (33371/62500)⟩, ⟨369, true, (30651/125000)⟩, ⟨469, true, (5827/15625)⟩, ⟨259, false, (338443/500000)⟩, ⟨135, true, (272101/500000)⟩, ⟨49, true, (707213/1000000)⟩, ⟨59, false, (29639/50000)⟩, ⟨124, false, (803451/1000000)⟩, ⟨239, false, (628903/1000000)⟩, ⟨246, true, (42887/125000)⟩, ⟨46, true, (55617/250000)⟩, ⟨36, true, (16427/100000)⟩, ⟨236, true, (10811/62500)⟩, ⟨149, true, (228927/1000000)⟩, ⟨139, true, (255757/1000000)⟩, ⟨579, true, (22143/125000)⟩, ⟨347, true, (43313/250000)⟩, ⟨26, true, (93841/1000000)⟩, ⟨124, true, (75367/125000)⟩, ⟨235, false, (3769/6250)⟩, ⟨359, true, (482141/1000000)⟩, ⟨259, true, (453069/1000000)⟩, ⟨248, true, (71361/500000)⟩, ⟨349, true, (15409/31250)⟩, ⟨239, true, (77867/200000)⟩, ⟨234, true, (34581/250000)⟩, ⟨235, true, (171673/500000)⟩, ⟨24, true, (86097/500000)⟩, ⟨456, true, (436133/1000000)⟩, ⟨123, true, (5589/15625)⟩, ⟨59, true, (100503/250000)⟩, ⟨79, false, (9829/15625)⟩, ⟨356, false, (535517/1000000)⟩, ⟨135, false, (645029/1000000)⟩, ⟨134, false, (578233/1000000)⟩, ⟨13, true, (371157/1000000)⟩, ⟨569, true, (54003/250000)⟩, ⟨459, true, (71621/200000)⟩, ⟨125, true, (107461/200000)⟩, ⟨245, true, (267901/500000)⟩, ⟨15, true, (371157/1000000)⟩, ⟨39, true, (470681/1000000)⟩, ⟨157, true, (95881/500000)⟩, ⟨147, true, (27401/200000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 31, 32, 33, 34, 36, 37, 38, 40, 42, 47, 50, 51, 52, 53, 54, 57, 59, 60, 64, 65, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 58, [69, 44, 41, 17, 36, 58, 34], ⟨47, true, (265883/1000000)⟩⟩, ⟨.polynomial 59, [28, 45, 40, 18, 31, 59, 35], ⟨247, true, (268817/1000000)⟩⟩, ⟨.polynomial 83, [41, 59, 58, 0, 65, 60, 6], ⟨147, true, (149089/1000000)⟩⟩, ⟨.polynomial 91, [30, 17, 42, 27, 33, 41, 37], ⟨249, true, (36559/50000)⟩⟩, ⟨.polynomial 91, [38, 54, 31, 18, 34, 42, 28], ⟨125, false, (22709/31250)⟩⟩, ⟨.polynomial 91, [39, 55, 32, 19, 35, 43, 44], ⟨349, false, (333443/500000)⟩⟩, ⟨.polynomial 91, [40, 56, 33, 20, 45, 30, 44], ⟨123, false, (19327/31250)⟩⟩, ⟨.polynomial 22, [35, 44, 3, 75, 78, 36, 59], ⟨256, true, (270657/1000000)⟩⟩]
def state68 : List Endpoint := [⟨256, true, (270657/1000000)⟩, ⟨123, false, (19327/31250)⟩, ⟨349, false, (333443/500000)⟩, ⟨125, false, (22709/31250)⟩, ⟨249, true, (36559/50000)⟩, ⟨147, true, (149089/1000000)⟩, ⟨247, true, (268817/1000000)⟩, ⟨47, true, (265883/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 60, [78, 24, 14, 68, 50, 66, 2], ⟨57, true, (239609/1000000)⟩⟩, ⟨.polynomial 61, [35, 52, 28, 69, 39, 67, 44], ⟨257, true, (25047/125000)⟩⟩, ⟨.polynomial 92, [29, 26, 24, 0, 73, 68, 60], ⟨157, true, (2549/12500)⟩⟩, ⟨.polynomial 103, [37, 66, 35, 75, 7, 70, 20], ⟨146, true, (40299/200000)⟩⟩, ⟨.polynomial 104, [52, 67, 50, 76, 34, 0, 62], ⟨156, true, (1593/8000)⟩⟩, ⟨.polynomial 105, [31, 79, 75], ⟨29, true, (279841/1000000)⟩⟩, ⟨.polynomial 24, [26, 80, 16], ⟨39, true, (251239/500000)⟩⟩, ⟨.polynomial 106, [16, 47, 15], ⟨39, false, (154871/200000)⟩⟩]
def state69 : List Endpoint := [⟨39, false, (154871/200000)⟩, ⟨39, true, (251239/500000)⟩, ⟨29, true, (279841/1000000)⟩, ⟨156, true, (1593/8000)⟩, ⟨146, true, (40299/200000)⟩, ⟨157, true, (2549/12500)⟩, ⟨257, true, (25047/125000)⟩, ⟨57, true, (239609/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 25, [15, 7, 74], ⟨45, true, (149623/250000)⟩⟩, ⟨.polynomial 93, [28, 84, 5], ⟨14, true, (516963/1000000)⟩⟩, ⟨.polynomial 27, [86, 85, 5], ⟨15, true, (3081/8000)⟩⟩, ⟨.polynomial 29, [32, 83, 78], ⟨123, true, (5609/15625)⟩⟩, ⟨.polynomial 69, [18, 10, 78], ⟨245, true, (562193/1000000)⟩⟩, ⟨.polynomial 30, [13, 85, 8], ⟨125, true, (281391/500000)⟩⟩, ⟨.polynomial 31, [39, 82, 80], ⟨345, true, (89813/250000)⟩⟩, ⟨.polynomial 32, [81, 20, 12], ⟨145, true, (446009/1000000)⟩⟩]
def state70 : List Endpoint := [⟨145, true, (446009/1000000)⟩, ⟨345, true, (89813/250000)⟩, ⟨125, true, (281391/500000)⟩, ⟨245, true, (562193/1000000)⟩, ⟨123, true, (5609/15625)⟩, ⟨15, true, (3081/8000)⟩, ⟨14, true, (516963/1000000)⟩, ⟨45, true, (149623/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 33, [82, 81, 40], ⟨459, true, (45393/125000)⟩⟩, ⟨.polynomial 89, [46, 58], ⟨569, true, (229751/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (3081/8000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (553991/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨135, false, (160187/250000)⟩⟩, ⟨.polynomial 36, [34], ⟨345, false, (227899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 92, 96, 48, 21, 20, 46], ⟨567, true, (193671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [84, 89, 22, 30, 101, 8], ⟨347, true, (35333/200000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (35333/200000)⟩, ⟨567, true, (193671/1000000)⟩, ⟨345, false, (227899/500000)⟩, ⟨135, false, (160187/250000)⟩, ⟨134, false, (553991/1000000)⟩, ⟨13, true, (3081/8000)⟩, ⟨569, true, (229751/1000000)⟩, ⟨459, true, (45393/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨347, true, (35333/200000)⟩, ⟨567, true, (193671/1000000)⟩, ⟨345, false, (227899/500000)⟩, ⟨135, false, (160187/250000)⟩, ⟨134, false, (553991/1000000)⟩, ⟨13, true, (3081/8000)⟩, ⟨569, true, (229751/1000000)⟩, ⟨459, true, (45393/125000)⟩, ⟨145, true, (446009/1000000)⟩, ⟨345, true, (89813/250000)⟩, ⟨125, true, (281391/500000)⟩, ⟨245, true, (562193/1000000)⟩, ⟨123, true, (5609/15625)⟩, ⟨15, true, (3081/8000)⟩, ⟨14, true, (516963/1000000)⟩, ⟨45, true, (149623/250000)⟩, ⟨39, false, (154871/200000)⟩, ⟨39, true, (251239/500000)⟩, ⟨29, true, (279841/1000000)⟩, ⟨146, true, (40299/200000)⟩, ⟨57, true, (239609/1000000)⟩, ⟨256, true, (270657/1000000)⟩, ⟨123, false, (19327/31250)⟩, ⟨125, false, (22709/31250)⟩, ⟨249, true, (36559/50000)⟩, ⟨147, true, (149089/1000000)⟩, ⟨247, true, (268817/1000000)⟩, ⟨47, true, (265883/1000000)⟩, ⟨379, true, (388637/1000000)⟩, ⟨369, true, (30651/125000)⟩, ⟨469, true, (5827/15625)⟩, ⟨259, false, (338443/500000)⟩, ⟨135, true, (272101/500000)⟩, ⟨49, true, (707213/1000000)⟩, ⟨59, false, (29639/50000)⟩, ⟨124, false, (803451/1000000)⟩, ⟨246, true, (42887/125000)⟩, ⟨46, true, (55617/250000)⟩, ⟨149, true, (228927/1000000)⟩, ⟨139, true, (255757/1000000)⟩, ⟨235, false, (3769/6250)⟩, ⟨359, true, (482141/1000000)⟩, ⟨248, true, (71361/500000)⟩, ⟨349, true, (15409/31250)⟩, ⟨239, true, (77867/200000)⟩, ⟨234, true, (34581/250000)⟩, ⟨235, true, (171673/500000)⟩, ⟨59, true, (100503/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨289, false, (87610553509/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 46, 47, 52, 53, 55, 56, 57, 58, 59, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [56, 59, 20, 27, 5, 4, 3], ⟨137, false, (472351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,6, false⟩, [57, 60, 21, 28, 38, 50], ⟨467, false, (123959/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,1, false⟩, [58, 61, 22, 29, 15, 10], ⟨157, true, (51697/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,9, false⟩, [59, 62, 23, 30, 50, 10], ⟨579, true, (180289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [59, 34, 71, 41, 75, 21], ⟨36, true, (164827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [39, 11, 72, 74, 78, 51, 49], ⟨236, true, (178767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,4, false⟩, [40, 12, 73, 75, 77, 15, 49], ⟨346, true, (2627/8000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,9, true⟩, [41, 13, 74, 76, 62, 14], ⟨469, false, (2073/4000)⟩⟩]
def state72 : List Endpoint := [⟨469, false, (2073/4000)⟩, ⟨346, true, (2627/8000)⟩, ⟨236, true, (178767/1000000)⟩, ⟨36, true, (164827/1000000)⟩, ⟨579, true, (180289/1000000)⟩, ⟨157, true, (51697/250000)⟩, ⟨467, false, (123959/500000)⟩, ⟨137, false, (472351/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [30, 68, 73, 2, 34, 8, 33], ⟨467, true, (171239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [44, 28, 74, 45, 20, 32], ⟨256, false, (49407/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,5, true⟩, [45, 29, 75, 46, 50, 19, 13], ⟨356, false, (515541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [46, 30, 76, 47, 75, 49], ⟨169, true, (24117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [14, 71, 73, 12, 83, 68], ⟨47, false, (350551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [15, 72, 74, 13, 18, 27, 26], ⟨17, true, (51503/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [16, 73, 75, 14, 9, 51, 83], ⟨67, true, (134071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [17, 74, 76, 15, 44, 45, 21], ⟨679, true, (131059/500000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (131059/500000)⟩, ⟨67, true, (134071/1000000)⟩, ⟨17, true, (51503/125000)⟩, ⟨47, false, (350551/1000000)⟩, ⟨169, true, (24117/250000)⟩, ⟨356, false, (515541/1000000)⟩, ⟨256, false, (49407/125000)⟩, ⟨467, true, (171239/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [66, 13, 41, 75, 72, 29], ⟨57, false, (325777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [67, 14, 42, 76, 62, 63, 29], ⟨237, true, (7189/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [68, 15, 43, 77, 71, 49, 82], ⟨279, false, (125963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [67, 15, 77, 78, 90, 89, 36], ⟨37, true, (377051/1000000)⟩⟩, ⟨.polynomial 42, [89, 87, 26], ⟨59, true, (415751/1000000)⟩⟩, ⟨.polynomial 43, [6, 88, 5], ⟨79, true, (489189/1000000)⟩⟩, ⟨.polynomial 70, [16, 87, 82], ⟨123, true, (364767/1000000)⟩⟩, ⟨.polynomial 107, [88, 86, 11], ⟨129, true, (70617/250000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (70617/250000)⟩, ⟨123, true, (364767/1000000)⟩, ⟨79, true, (489189/1000000)⟩, ⟨59, true, (415751/1000000)⟩, ⟨37, true, (377051/1000000)⟩, ⟨279, false, (125963/200000)⟩, ⟨237, true, (7189/31250)⟩, ⟨57, false, (325777/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 0, [24, 85, 83], ⟨345, true, (72533/200000)⟩⟩, ⟨.polynomial 44, [84, 50, 22], ⟨145, true, (448877/1000000)⟩⟩, ⟨.polynomial 63, [85, 17, 27], ⟨456, true, (45791/100000)⟩⟩, ⟨.polynomial 45, [86, 85, 23], ⟨459, true, (366289/1000000)⟩⟩, ⟨.polynomial 80, [101, 61, 46, 99, 44], ⟨24, true, (93723/500000)⟩⟩, ⟨.polynomial 64, [0, 8, 47, 44, 84], ⟨25, true, (292771/1000000)⟩⟩, ⟨.polynomial 108, [96, 54, 74, 72, 82], ⟨234, true, (1763/12500)⟩⟩, ⟨.polynomial 109, [102, 63, 36, 6, 35], ⟨35, true, (132691/250000)⟩⟩]
def state75 : List Endpoint := [⟨35, true, (132691/250000)⟩, ⟨234, true, (1763/12500)⟩, ⟨25, true, (292771/1000000)⟩, ⟨24, true, (93723/500000)⟩, ⟨459, true, (366289/1000000)⟩, ⟨456, true, (45791/100000)⟩, ⟨145, true, (448877/1000000)⟩, ⟨345, true, (72533/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨35, true, (132691/250000)⟩, ⟨234, true, (1763/12500)⟩, ⟨25, true, (292771/1000000)⟩, ⟨459, true, (366289/1000000)⟩, ⟨456, true, (45791/100000)⟩, ⟨145, true, (448877/1000000)⟩, ⟨345, true, (72533/200000)⟩, ⟨129, true, (70617/250000)⟩, ⟨123, true, (364767/1000000)⟩, ⟨79, true, (489189/1000000)⟩, ⟨59, true, (415751/1000000)⟩, ⟨37, true, (377051/1000000)⟩, ⟨279, false, (125963/200000)⟩, ⟨237, true, (7189/31250)⟩, ⟨57, false, (325777/1000000)⟩, ⟨67, true, (134071/1000000)⟩, ⟨17, true, (51503/125000)⟩, ⟨47, false, (350551/1000000)⟩, ⟨356, false, (515541/1000000)⟩, ⟨256, false, (49407/125000)⟩, ⟨469, false, (2073/4000)⟩, ⟨346, true, (2627/8000)⟩, ⟨467, false, (123959/500000)⟩, ⟨137, false, (472351/1000000)⟩, ⟨135, false, (160187/250000)⟩, ⟨134, false, (553991/1000000)⟩, ⟨13, true, (3081/8000)⟩, ⟨125, true, (281391/500000)⟩, ⟨15, true, (3081/8000)⟩, ⟨14, true, (516963/1000000)⟩, ⟨45, true, (149623/250000)⟩, ⟨29, true, (279841/1000000)⟩, ⟨57, true, (239609/1000000)⟩, ⟨256, true, (270657/1000000)⟩, ⟨125, false, (22709/31250)⟩, ⟨47, true, (265883/1000000)⟩, ⟨379, true, (388637/1000000)⟩, ⟨135, true, (272101/500000)⟩, ⟨49, true, (707213/1000000)⟩, ⟨246, true, (42887/125000)⟩, ⟨46, true, (55617/250000)⟩, ⟨139, true, (255757/1000000)⟩, ⟨359, true, (482141/1000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨358, false, (939/2000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 30, 31, 35, 36, 37, 42, 45, 46, 47, 50, 52, 53, 55, 59, 60, 64, 65, 68, 69, 71, 73, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 110, [26, 36, 11, 41, 23], ⟨39, true, (260513/500000)⟩⟩, ⟨.polynomial 47, [2, 38, 9, 7, 26], ⟨235, true, (377339/1000000)⟩⟩, ⟨.polynomial 48, [0, 56, 59, 8, 46], ⟨234, true, (73291/500000)⟩⟩, ⟨.polynomial 72, [1, 44, 11, 45, 27], ⟨239, true, (425091/1000000)⟩⟩, ⟨.polynomial 111, [65, 9, 33, 10, 52], ⟨134, true, (456249/1000000)⟩⟩, ⟨.polynomial 84, [66, 8, 43, 11, 53], ⟨349, true, (522293/1000000)⟩⟩, ⟨.polynomial 98, [54, 30, 34, 12, 11], ⟨35, false, (673781/1000000)⟩⟩, ⟨.polynomial 98, [55, 31, 7, 12, 13], ⟨15, false, (28107/50000)⟩⟩]
def state76 : List Endpoint := [⟨15, false, (28107/50000)⟩, ⟨35, false, (673781/1000000)⟩, ⟨349, true, (522293/1000000)⟩, ⟨134, true, (456249/1000000)⟩, ⟨239, true, (425091/1000000)⟩, ⟨234, true, (73291/500000)⟩, ⟨235, true, (377339/1000000)⟩, ⟨39, true, (260513/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 7, [8, 11, 18, 14, 56], ⟨359, true, (500277/1000000)⟩⟩, ⟨.polynomial 112, [37, 60, 41, 14, 57], ⟨157, true, (25973/125000)⟩⟩, ⟨.polynomial 81, [8, 15, 37, 16, 34], ⟨245, true, (582881/1000000)⟩⟩, ⟨.polynomial 113, [9, 1, 38, 64, 35], ⟨257, true, (12753/62500)⟩⟩, ⟨.polynomial 114, [10, 61, 39, 3, 36], ⟨259, true, (494171/1000000)⟩⟩, ⟨.polynomial 115, [40, 64, 1, 18, 59], ⟨157, true, (41719/200000)⟩⟩, ⟨.polynomial 85, [40, 19, 42, 9, 38], ⟨14, true, (54403/100000)⟩⟩, ⟨.polynomial 74, [23, 20, 42, 10, 39], ⟨124, true, (65627/100000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (65627/100000)⟩, ⟨14, true, (54403/100000)⟩, ⟨157, true, (41719/200000)⟩, ⟨259, true, (494171/1000000)⟩, ⟨257, true, (12753/62500)⟩, ⟨245, true, (582881/1000000)⟩, ⟨157, true, (25973/125000)⟩, ⟨359, true, (500277/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 12, [0, 65, 23, 21, 50], ⟨149, true, (258469/1000000)⟩⟩, ⟨.polynomial 99, [57, 72, 75, 56, 37], ⟨26, true, (10149/100000)⟩⟩, ⟨.polynomial 51, [29, 69, 53, 71, 32], ⟨347, true, (183539/1000000)⟩⟩, ⟨.polynomial 116, [30, 5, 35, 72, 42], ⟨57, true, (247631/1000000)⟩⟩, ⟨.polynomial 52, [0, 70, 29, 71, 37], ⟨579, true, (7819/40000)⟩⟩, ⟨.polynomial 100, [17, 4, 28, 15, 66], ⟨139, true, (9183/31250)⟩⟩, ⟨.polynomial 117, [11, 21, 25, 85, 9, 83, 67], ⟨35, true, (545619/1000000)⟩⟩, ⟨.polynomial 13, [31, 83, 75, 25, 79, 0, 15], ⟨236, true, (199049/1000000)⟩⟩]
def state78 : List Endpoint := [⟨236, true, (199049/1000000)⟩, ⟨35, true, (545619/1000000)⟩, ⟨139, true, (9183/31250)⟩, ⟨579, true, (7819/40000)⟩, ⟨57, true, (247631/1000000)⟩, ⟨347, true, (183539/1000000)⟩, ⟨26, true, (10149/100000)⟩, ⟨149, true, (258469/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨236, true, (199049/1000000)⟩, ⟨139, true, (9183/31250)⟩, ⟨579, true, (7819/40000)⟩, ⟨347, true, (183539/1000000)⟩, ⟨26, true, (10149/100000)⟩, ⟨124, true, (65627/100000)⟩, ⟨14, true, (54403/100000)⟩, ⟨259, true, (494171/1000000)⟩, ⟨245, true, (582881/1000000)⟩, ⟨359, true, (500277/1000000)⟩, ⟨35, false, (673781/1000000)⟩, ⟨349, true, (522293/1000000)⟩, ⟨134, true, (456249/1000000)⟩, ⟨239, true, (425091/1000000)⟩, ⟨234, true, (73291/500000)⟩, ⟨235, true, (377339/1000000)⟩, ⟨25, true, (292771/1000000)⟩, ⟨459, true, (366289/1000000)⟩, ⟨456, true, (45791/100000)⟩, ⟨145, true, (448877/1000000)⟩, ⟨345, true, (72533/200000)⟩, ⟨129, true, (70617/250000)⟩, ⟨123, true, (364767/1000000)⟩, ⟨59, true, (415751/1000000)⟩, ⟨37, true, (377051/1000000)⟩, ⟨279, false, (125963/200000)⟩, ⟨237, true, (7189/31250)⟩, ⟨67, true, (134071/1000000)⟩, ⟨47, false, (350551/1000000)⟩, ⟨356, false, (515541/1000000)⟩, ⟨256, false, (49407/125000)⟩, ⟨346, true, (2627/8000)⟩, ⟨467, false, (123959/500000)⟩, ⟨137, false, (472351/1000000)⟩, ⟨135, false, (160187/250000)⟩, ⟨13, true, (3081/8000)⟩, ⟨15, true, (3081/8000)⟩, ⟨45, true, (149623/250000)⟩, ⟨29, true, (279841/1000000)⟩, ⟨256, true, (270657/1000000)⟩, ⟨379, true, (388637/1000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 2, 3, 5, 6, 8, 9, 11, 13, 15, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 48, 50, 52, 54, 55, 57, 60, 67, 69, 71, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [26, 51, 40, 4, 13, 27, 25], ⟨36, true, (93543/500000)⟩⟩, ⟨.polynomial 53, [21, 53, 20, 0, 13, 54, 35], ⟨46, true, (124961/500000)⟩⟩, ⟨.polynomial 118, [46, 16, 3, 10, 11, 7, 44], ⟨135, true, (585913/1000000)⟩⟩, ⟨.polynomial 118, [37, 45, 47, 17, 12, 8, 11], ⟨139, false, (188131/500000)⟩⟩, ⟨.polynomial 118, [38, 46, 48, 18, 5, 12, 13], ⟨124, false, (752283/1000000)⟩⟩, ⟨.polynomial 82, [59, 55, 36, 60, 3, 27, 0], ⟨36, true, (49211/250000)⟩⟩, ⟨.polynomial 54, [43, 27, 23, 61, 29, 11, 49], ⟨125, true, (141953/250000)⟩⟩, ⟨.polynomial 119, [61, 46, 27, 11, 44, 7, 17], ⟨246, true, (345379/1000000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (345379/1000000)⟩, ⟨125, true, (141953/250000)⟩, ⟨36, true, (49211/250000)⟩, ⟨124, false, (752283/1000000)⟩, ⟨139, false, (188131/500000)⟩, ⟨135, true, (585913/1000000)⟩, ⟨46, true, (124961/500000)⟩, ⟨36, true, (93543/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 101, [45, 57, 25, 12, 31, 0, 51], ⟨256, true, (282049/1000000)⟩⟩, ⟨.polynomial 76, [29, 59, 28, 9, 21, 0, 43], ⟨246, true, (392917/1000000)⟩⟩, ⟨.polynomial 120, [7, 59, 54, 10, 19, 60, 40], ⟨139, true, (75601/250000)⟩⟩, ⟨.polynomial 120, [8, 60, 55, 11, 20, 61, 7], ⟨256, true, (31767/100000)⟩⟩, ⟨.polynomial 121, [31, 61, 56, 2, 29, 62, 42], ⟨149, true, (1137/4000)⟩⟩, ⟨.polynomial 122, [67, 20, 33, 51, 50, 26, 55], ⟨35, true, (566329/1000000)⟩⟩, ⟨.polynomial 55, [56, 48, 1, 29, 35, 34, 23], ⟨124, false, (702741/1000000)⟩⟩, ⟨.polynomial 55, [57, 49, 2, 30, 36, 35, 20], ⟨359, false, (267851/500000)⟩⟩]
def state80 : List Endpoint := [⟨359, false, (267851/500000)⟩, ⟨124, false, (702741/1000000)⟩, ⟨35, true, (566329/1000000)⟩, ⟨149, true, (1137/4000)⟩, ⟨256, true, (31767/100000)⟩, ⟨139, true, (75601/250000)⟩, ⟨246, true, (392917/1000000)⟩, ⟨256, true, (282049/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 55, [21, 25, 3, 31, 37, 36, 50], ⟨249, true, (839669/1000000)⟩⟩, ⟨.polynomial 55, [22, 26, 4, 32, 38, 37, 59], ⟨135, true, (614207/1000000)⟩⟩, ⟨.polynomial 56, [61, 52, 35, 53, 41, 30, 7], ⟨45, false, (682363/1000000)⟩⟩, ⟨.polynomial 56, [62, 53, 36, 54, 42, 31, 56], ⟨139, false, (172391/500000)⟩⟩, ⟨.polynomial 56, [63, 54, 57, 9, 43, 32, 37], ⟨13, false, (14199/31250)⟩⟩, ⟨.polynomial 56, [58, 10, 38, 56, 44, 33, 55], ⟨49, true, (798659/1000000)⟩⟩, ⟨.polynomial 18, [75, 11, 73, 4, 45, 69, 1], ⟨569, true, (272707/1000000)⟩⟩, ⟨.polynomial 90, [65, 57, 31, 12, 40, 45, 35], ⟨259, false, (34437/62500)⟩⟩]
def state81 : List Endpoint := [⟨259, false, (34437/62500)⟩, ⟨569, true, (272707/1000000)⟩, ⟨49, true, (798659/1000000)⟩, ⟨13, false, (14199/31250)⟩, ⟨139, false, (172391/500000)⟩, ⟨45, false, (682363/1000000)⟩, ⟨135, true, (614207/1000000)⟩, ⟨249, true, (839669/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 19, [42, 13, 1, 36, 41, 71, 58], ⟨469, true, (463459/1000000)⟩⟩, ⟨.polynomial 123, [71, 14, 27, 37, 70, 7, 58], ⟨459, true, (1154/3125)⟩⟩, ⟨.polynomial 57, [13, 26, 47, 57, 9, 73, 11], ⟨369, true, (40453/125000)⟩⟩, ⟨.polynomial 102, [46, 51, 63, 30, 33, 75, 60], ⟨45, true, (615071/1000000)⟩⟩, ⟨.polynomial 67, [2, 52, 51, 31, 6, 76, 9], ⟨379, true, (53091/125000)⟩⟩, ⟨.polynomial 124, [71, 62, 16, 55, 50, 32, 0], ⟨124, false, (349073/500000)⟩⟩, ⟨.polynomial 124, [72, 63, 17, 56, 51, 33, 35], ⟨379, false, (45183/100000)⟩⟩, ⟨.polynomial 125, [21, 2, 6, 57, 80, 34, 73], ⟨367, true, (165859/500000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (165859/500000)⟩, ⟨379, false, (45183/100000)⟩, ⟨124, false, (349073/500000)⟩, ⟨379, true, (53091/125000)⟩, ⟨45, true, (615071/1000000)⟩, ⟨369, true, (40453/125000)⟩, ⟨459, true, (1154/3125)⟩, ⟨469, true, (463459/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨367, true, (165859/500000)⟩, ⟨379, false, (45183/100000)⟩, ⟨124, false, (349073/500000)⟩, ⟨45, true, (615071/1000000)⟩, ⟨369, true, (40453/125000)⟩, ⟨459, true, (1154/3125)⟩, ⟨469, true, (463459/1000000)⟩, ⟨259, false, (34437/62500)⟩, ⟨569, true, (272707/1000000)⟩, ⟨139, false, (172391/500000)⟩, ⟨359, false, (267851/500000)⟩, ⟨35, true, (566329/1000000)⟩, ⟨149, true, (1137/4000)⟩, ⟨256, true, (31767/100000)⟩, ⟨125, true, (141953/250000)⟩, ⟨36, true, (49211/250000)⟩, ⟨236, true, (199049/1000000)⟩, ⟨347, true, (183539/1000000)⟩, ⟨349, true, (522293/1000000)⟩, ⟨134, true, (456249/1000000)⟩, ⟨234, true, (73291/500000)⟩, ⟨235, true, (377339/1000000)⟩, ⟨25, true, (292771/1000000)⟩, ⟨345, true, (72533/200000)⟩, ⟨129, true, (70617/250000)⟩, ⟨123, true, (364767/1000000)⟩, ⟨59, true, (415751/1000000)⟩, ⟨47, false, (350551/1000000)⟩, ⟨356, false, (515541/1000000)⟩, ⟨467, false, (123959/500000)⟩, ⟨137, false, (472351/1000000)⟩, ⟨135, false, (160187/250000)⟩, ⟨15, true, (3081/8000)⟩, ⟨29, true, (279841/1000000)⟩, ⟨456, false, (53653442703/100000000000)⟩, ⟨249, false, (8759524693/10000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 16, 18, 19, 20, 25, 26, 32, 35, 43, 44, 46, 47, 48, 52, 53, 54, 55, 60, 61, 64, 65, 66, 68, 70, 73, 74, 76, 77, 78, 80, 83] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 126, [8, 17, 6, 39, 5, 0, 1], ⟨456, true, (477283/1000000)⟩⟩, ⟨.polynomial 127, [16, 6, 5, 4, 41, 24, 35], ⟨39, true, (569339/1000000)⟩⟩, ⟨.polynomial 128, [9, 29, 24, 39, 35, 40, 28], ⟨247, false, (67299/200000)⟩⟩, ⟨.polynomial 20, [14, 40, 29, 20, 1, 41, 13], ⟨47, true, (169799/500000)⟩⟩, ⟨.polynomial 20, [14, 31, 15, 41, 30, 21, 42], ⟨39, false, (158107/250000)⟩⟩, ⟨.polynomial 129, [0, 34, 9, 1, 45, 22, 42], ⟨36, false, (80159/250000)⟩⟩, ⟨.polynomial 129, [21, 43, 10, 2, 46, 23, 1], ⟨467, true, (114857/500000)⟩⟩, ⟨.polynomial 59, [38, 4, 21, 24, 32, 45, 28], ⟨147, false, (41061/200000)⟩⟩]
def state83 : List Endpoint := [⟨147, false, (41061/200000)⟩, ⟨467, true, (114857/500000)⟩, ⟨36, false, (80159/250000)⟩, ⟨39, false, (158107/250000)⟩, ⟨47, true, (169799/500000)⟩, ⟨247, false, (67299/200000)⟩, ⟨39, true, (569339/1000000)⟩, ⟨456, true, (477283/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 130, [29, 1, 21, 25, 24, 46, 36], ⟨247, true, (63427/200000)⟩⟩, ⟨.polynomial 83, [16, 1, 45, 0, 33, 47, 23], ⟨479, false, (101017/1000000)⟩⟩, ⟨.polynomial 83, [17, 2, 24, 47, 34, 48, 1], ⟨159, false, (107353/1000000)⟩⟩, ⟨.polynomial 83, [25, 48, 47, 2, 35, 49, 18], ⟨147, true, (197043/1000000)⟩⟩, ⟨.polynomial 91, [33, 24, 26, 30, 37, 17, 47], ⟨135, true, (307393/500000)⟩⟩, ⟨.polynomial 91, [44, 48, 34, 25, 38, 18, 27], ⟨349, false, (562343/1000000)⟩⟩, ⟨.polynomial 131, [14, 19, 53, 20, 42, 4, 0], ⟨567, true, (201869/1000000)⟩⟩, ⟨.polynomial 132, [19, 47, 55, 2, 9, 4, 10], ⟨156, true, (233053/1000000)⟩⟩]
def state84 : List Endpoint := [⟨156, true, (233053/1000000)⟩, ⟨567, true, (201869/1000000)⟩, ⟨349, false, (562343/1000000)⟩, ⟨135, true, (307393/500000)⟩, ⟨147, true, (197043/1000000)⟩, ⟨159, false, (107353/1000000)⟩, ⟨479, false, (101017/1000000)⟩, ⟨247, true, (63427/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨156, true, (233053/1000000)⟩, ⟨567, true, (201869/1000000)⟩, ⟨147, true, (197043/1000000)⟩, ⟨456, true, (477283/1000000)⟩, ⟨124, false, (349073/500000)⟩, ⟨569, true, (272707/1000000)⟩, ⟨139, false, (172391/500000)⟩, ⟨256, true, (31767/100000)⟩, ⟨347, true, (183539/1000000)⟩, ⟨349, true, (522293/1000000)⟩, ⟨134, true, (456249/1000000)⟩, ⟨234, true, (73291/500000)⟩, ⟨129, true, (70617/250000)⟩, ⟨123, true, (364767/1000000)⟩, ⟨356, false, (515541/1000000)⟩, ⟨137, false, (472351/1000000)⟩, ⟨249, false, (8759524693/10000000000)⟩]
theorem retainChecked85 : references state84 [0, 1, 4, 15, 18, 24, 25, 29, 33, 34, 35, 36, 40, 41, 44, 46, 51] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 133, [4, 14, 11, 0, 13, 3, 10], ⟨256, false, (5194/15625)⟩⟩, ⟨.polynomial 133, [12, 1, 11, 8, 14, 4, 5], ⟨356, true, (31619/62500)⟩⟩, ⟨.polynomial 133, [6, 16, 13, 2, 12, 9, 15], ⟨456, false, (30983/62500)⟩⟩, ⟨.polynomial 134, [19, 17, 14, 8, 12, 10, 6], ⟨239, false, (514787/1000000)⟩⟩, ⟨.polynomial 135, [17, 9, 16, 2, 10, 3, 0], ⟨156, true, (24819/100000)⟩⟩, ⟨.polynomial 136, [20, 2, 7, 3, 13, 0, 6], ⟨134, false, (88097/200000)⟩⟩]
def state85 : List Endpoint := [⟨134, false, (88097/200000)⟩, ⟨156, true, (24819/100000)⟩, ⟨239, false, (514787/1000000)⟩, ⟨456, false, (30983/62500)⟩, ⟨356, true, (31619/62500)⟩, ⟨256, false, (5194/15625)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 16) (u := 0) (low := (456249/1000000)) (high := (88097/200000))
    hstate85 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hAPS hBFQ hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmmp
