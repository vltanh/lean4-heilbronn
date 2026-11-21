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

/-! The scalar contradiction of the HA/EF route Rmpmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmppp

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

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb22 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨345, false, (939/2000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨123, false, (327102806639/500000000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨49, false, (838242411329/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨35, false, (8711/10000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨349, true, (26001340979/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22172526979/62500000000)⟩, ⟨249, true, (170960175171/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,1) true (2784802173/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2784802173/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (746759/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((746759/1000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (747269/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((747269/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,5) true (8711/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((8711/10000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1061/2000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1061/2000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (26001340979/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-26001340979/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,5) true (1289/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1289/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (249381960329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-249381960329/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (-1,[249, 56]), (1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,7,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (1,[239, 57]), (-1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,0,7,8,9⟩
def clause : Clause := [[(1,[47, 489]), (-1,[48, 479]), (-1,[49, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,6,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    signed_clause hs C77.terms (by
      have h := p.upper_area.2
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 58, 64, 62, 15], ⟨25, true, (211443/1000000)⟩⟩, ⟨.polynomial 1, [52, 28, 51, 31, 2], ⟨247, true, (129869/1000000)⟩⟩, ⟨.polynomial 2, [42, 29, 41, 32, 3], ⟨347, true, (95501/1000000)⟩⟩, ⟨.polynomial 3, [42, 32, 40, 35, 7], ⟨148, true, (143023/1000000)⟩⟩, ⟨.polynomial 4, [41, 32, 40, 33, 8], ⟨489, true, (106769/1000000)⟩⟩, ⟨.polynomial 5, [52, 39, 51, 40, 15], ⟨157, true, (110173/1000000)⟩⟩, ⟨.polynomial 6, [56, 39, 50, 45, 15], ⟨146, true, (33471/250000)⟩⟩, ⟨.polynomial 7, [54, 40, 51, 42, 16], ⟨156, true, (62923/500000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (62923/500000)⟩, ⟨146, true, (33471/250000)⟩, ⟨157, true, (110173/1000000)⟩, ⟨489, true, (106769/1000000)⟩, ⟨148, true, (143023/1000000)⟩, ⟨347, true, (95501/1000000)⟩, ⟨247, true, (129869/1000000)⟩, ⟨25, true, (211443/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 32, 50, 43, 14], ⟨139, true, (105727/500000)⟩⟩, ⟨.polynomial 9, [59, 33, 51, 41, 15], ⟨149, true, (37751/250000)⟩⟩, ⟨.polynomial 10, [53, 34, 52, 35, 16], ⟨189, true, (1577/12500)⟩⟩, ⟨.polynomial 11, [64, 72, 44, 10, 55, 73, 23], ⟨236, true, (36283/250000)⟩⟩, ⟨.polynomial 12, [56, 71, 33, 11, 55, 73, 24], ⟨268, true, (5469/50000)⟩⟩, ⟨.polynomial 13, [46, 71, 33, 75, 4, 74, 25], ⟨369, true, (145133/1000000)⟩⟩, ⟨.polynomial 14, [68, 71, 49, 80, 67, 75, 20], ⟨36, true, (123051/1000000)⟩⟩, ⟨.polynomial 15, [66, 72, 47, 81, 65, 76, 21], ⟨46, true, (119463/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (119463/1000000)⟩, ⟨36, true, (123051/1000000)⟩, ⟨369, true, (145133/1000000)⟩, ⟨268, true, (5469/50000)⟩, ⟨236, true, (36283/250000)⟩, ⟨189, true, (1577/12500)⟩, ⟨149, true, (37751/250000)⟩, ⟨139, true, (105727/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [35, 56, 42, 51, 6, 50, 18], ⟨147, true, (50463/500000)⟩⟩, ⟨.polynomial 17, [78, 8, 72, 52, 75, 50, 33], ⟨569, true, (145133/1000000)⟩⟩, ⟨.polynomial 18, [49, 9, 0, 57, 46, 51, 21], ⟨469, true, (85663/500000)⟩⟩, ⟨.polynomial 19, [73, 2, 53, 69, 65, 58, 20], ⟨237, true, (207817/1000000)⟩⟩, ⟨.polynomial 20, [66, 16, 43, 70, 65, 3, 21], ⟨278, true, (157721/1000000)⟩⟩, ⟨.polynomial 21, [56, 47, 45, 18, 12, 51, 23], ⟨147, true, (20859/200000)⟩⟩, ⟨.polynomial 22, [16, 17, 45, 12, 47, 48, 22], ⟨178, true, (13951/125000)⟩⟩, ⟨.polynomial 23, [91, 5, 71, 84, 87, 54, 36], ⟨256, true, (158777/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (158777/1000000)⟩, ⟨178, true, (13951/125000)⟩, ⟨147, true, (20859/200000)⟩, ⟨278, true, (157721/1000000)⟩, ⟨237, true, (207817/1000000)⟩, ⟨469, true, (85663/500000)⟩, ⟨569, true, (145133/1000000)⟩, ⟨147, true, (50463/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 43, 71, 50, 74, 46, 25], ⟨279, true, (94553/500000)⟩⟩, ⟨.polynomial 25, [65, 44, 60, 51, 64, 47, 26], ⟨379, true, (92041/500000)⟩⟩, ⟨.polynomial 26, [11, 81, 12], ⟨39, true, (11287/31250)⟩⟩, ⟨.polynomial 27, [11, 82, 8], ⟨49, true, (383789/1000000)⟩⟩, ⟨.polynomial 28, [89, 83, 10], ⟨59, true, (331133/1000000)⟩⟩, ⟨.polynomial 29, [9, 75, 63], ⟨235, true, (393817/1000000)⟩⟩, ⟨.polynomial 30, [18, 74, 63], ⟨123, true, (82783/250000)⟩⟩, ⟨.polynomial 31, [29, 77, 61], ⟨245, true, (315869/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (315869/1000000)⟩, ⟨123, true, (82783/250000)⟩, ⟨235, true, (393817/1000000)⟩, ⟨59, true, (331133/1000000)⟩, ⟨49, true, (383789/1000000)⟩, ⟨39, true, (11287/31250)⟩, ⟨379, true, (92041/500000)⟩, ⟨279, true, (94553/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 76, 24], ⟨125, true, (377623/1000000)⟩⟩, ⟨.polynomial 33, [79, 12, 56], ⟨258, true, (343721/1000000)⟩⟩, ⟨.polynomial 34, [78, 21, 55], ⟨128, true, (14769/50000)⟩⟩, ⟨.polynomial 35, [69, 9, 57], ⟨359, true, (185041/500000)⟩⟩, ⟨.polynomial 36, [66, 14, 30], ⟨145, true, (76867/250000)⟩⟩, ⟨.polynomial 37, [31, 60, 14], ⟨158, true, (314781/1000000)⟩⟩, ⟨.polynomial 38, [8, 45], ⟨234, true, (2003/15625)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (173133/250000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (173133/250000)⟩, ⟨234, true, (2003/15625)⟩, ⟨158, true, (314781/1000000)⟩, ⟨145, true, (76867/250000)⟩, ⟨359, true, (185041/500000)⟩, ⟨128, true, (14769/50000)⟩, ⟨258, true, (343721/1000000)⟩, ⟨125, true, (377623/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 42, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 84, 98, 109, 105, 13, 7], ⟨356, true, (202799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 77, 101, 29, 16, 80, 34], ⟨469, true, (199591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 78, 102, 30, 16, 9, 69], ⟨569, true, (1039/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 38, 103, 107, 115, 16, 15], ⟨236, true, (84807/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [59, 39, 104, 108, 112, 13, 12], ⟨268, true, (15741/100000)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (15741/100000)⟩, ⟨236, true, (84807/500000)⟩, ⟨569, true, (1039/6250)⟩, ⟨469, true, (199591/1000000)⟩, ⟨356, true, (202799/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨268, true, (15741/100000)⟩, ⟨236, true, (84807/500000)⟩, ⟨569, true, (1039/6250)⟩, ⟨469, true, (199591/1000000)⟩, ⟨356, true, (202799/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (173133/250000)⟩, ⟨234, true, (2003/15625)⟩, ⟨158, true, (314781/1000000)⟩, ⟨359, true, (185041/500000)⟩, ⟨128, true, (14769/50000)⟩, ⟨258, true, (343721/1000000)⟩, ⟨125, true, (377623/1000000)⟩, ⟨245, true, (315869/1000000)⟩, ⟨123, true, (82783/250000)⟩, ⟨235, true, (393817/1000000)⟩, ⟨39, true, (11287/31250)⟩, ⟨379, true, (92041/500000)⟩, ⟨279, true, (94553/500000)⟩, ⟨256, true, (158777/1000000)⟩, ⟨147, true, (20859/200000)⟩, ⟨237, true, (207817/1000000)⟩, ⟨46, true, (119463/1000000)⟩, ⟨189, true, (1577/12500)⟩, ⟨139, true, (105727/500000)⟩, ⟨146, true, (33471/250000)⟩, ⟨148, true, (143023/1000000)⟩, ⟨25, true, (211443/1000000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨345, false, (939/2000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨123, false, (327102806639/500000000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨59, false, (653833056799/1000000000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨35, false, (8711/10000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨349, true, (26001340979/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (1061/2000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 32, 37, 39, 41, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 97, 98, 100, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [41, 2, 72, 76, 77, 18], ⟨36, true, (126831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [41, 59, 69, 24, 84, 79, 44], ⟨47, false, (462841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [42, 60, 70, 25, 83, 1, 78], ⟨67, true, (9721/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [43, 61, 71, 26, 17, 62], ⟨157, true, (56509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [44, 62, 72, 27, 70, 30, 56], ⟨179, true, (13089/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [44, 62, 72, 6, 12, 10], ⟨26, false, (213603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [45, 63, 73, 7, 20, 65], ⟨156, true, (16137/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 64, 74, 8, 27, 26, 2], ⟨679, true, (146727/1000000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (146727/1000000)⟩, ⟨156, true, (16137/125000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨179, true, (13089/100000)⟩, ⟨157, true, (56509/500000)⟩, ⟨67, true, (9721/100000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨36, true, (126831/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [39, 4, 30, 64, 17, 25, 24], ⟨237, true, (105909/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [40, 5, 31, 65, 24, 79], ⟨247, true, (142431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [41, 6, 32, 66, 79, 23, 22], ⟨278, true, (86871/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [41, 61, 64, 67, 94, 40, 90], ⟨27, true, (24393/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [42, 62, 65, 68, 90, 89, 30], ⟨37, true, (348713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [43, 63, 66, 69, 83, 27, 79], ⟨127, true, (68571/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [44, 64, 67, 70, 42, 24, 39], ⟨178, true, (167371/1000000)⟩⟩, ⟨.polynomial 43, [2, 90, 73], ⟨35, true, (534713/1000000)⟩⟩]
def state7 : List Endpoint := [⟨35, true, (534713/1000000)⟩, ⟨178, true, (167371/1000000)⟩, ⟨127, true, (68571/200000)⟩, ⟨37, true, (348713/1000000)⟩, ⟨27, true, (24393/125000)⟩, ⟨278, true, (86871/500000)⟩, ⟨247, true, (142431/1000000)⟩, ⟨237, true, (105909/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [40, 88, 19], ⟨49, true, (206027/500000)⟩⟩, ⟨.polynomial 45, [93, 89, 19], ⟨59, true, (4403/12500)⟩⟩, ⟨.polynomial 46, [15, 90, 10], ⟨79, true, (336937/1000000)⟩⟩, ⟨.polynomial 47, [10, 87, 77], ⟨235, true, (198909/500000)⟩⟩, ⟨.polynomial 48, [21, 87, 77], ⟨123, true, (177807/500000)⟩⟩, ⟨.polynomial 49, [11, 89, 77], ⟨245, true, (328431/1000000)⟩⟩, ⟨.polynomial 50, [43, 89, 15], ⟨125, true, (380873/1000000)⟩⟩, ⟨.polynomial 51, [91, 12, 74], ⟨258, true, (179871/500000)⟩⟩]
def state8 : List Endpoint := [⟨258, true, (179871/500000)⟩, ⟨125, true, (380873/1000000)⟩, ⟨245, true, (328431/1000000)⟩, ⟨123, true, (177807/500000)⟩, ⟨235, true, (198909/500000)⟩, ⟨79, true, (336937/1000000)⟩, ⟨59, true, (4403/12500)⟩, ⟨49, true, (206027/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [91, 24, 73], ⟨128, true, (34341/100000)⟩⟩, ⟨.polynomial 53, [81, 47, 21], ⟨145, true, (310313/1000000)⟩⟩, ⟨.polynomial 54, [22, 77, 11], ⟨158, true, (373389/1000000)⟩⟩, ⟨.polynomial 0, [111, 9, 106, 11, 71], ⟨25, true, (221151/1000000)⟩⟩, ⟨.polynomial 55, [8, 54, 7, 39, 61], ⟨239, true, (7739/31250)⟩⟩, ⟨.polynomial 56, [38, 57, 99, 90, 37], ⟨248, true, (93453/1000000)⟩⟩, ⟨.polynomial 3, [93, 85, 91, 4, 64], ⟨148, true, (74613/500000)⟩⟩, ⟨.polynomial 57, [3, 89, 15, 99, 71], ⟨57, true, (94069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (94069/1000000)⟩, ⟨148, true, (74613/500000)⟩, ⟨248, true, (93453/1000000)⟩, ⟨239, true, (7739/31250)⟩, ⟨25, true, (221151/1000000)⟩, ⟨158, true, (373389/1000000)⟩, ⟨145, true, (310313/1000000)⟩, ⟨128, true, (34341/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, true, (94069/1000000)⟩, ⟨148, true, (74613/500000)⟩, ⟨248, true, (93453/1000000)⟩, ⟨239, true, (7739/31250)⟩, ⟨25, true, (221151/1000000)⟩, ⟨158, true, (373389/1000000)⟩, ⟨145, true, (310313/1000000)⟩, ⟨128, true, (34341/100000)⟩, ⟨258, true, (179871/500000)⟩, ⟨125, true, (380873/1000000)⟩, ⟨245, true, (328431/1000000)⟩, ⟨123, true, (177807/500000)⟩, ⟨235, true, (198909/500000)⟩, ⟨79, true, (336937/1000000)⟩, ⟨59, true, (4403/12500)⟩, ⟨49, true, (206027/500000)⟩, ⟨35, true, (534713/1000000)⟩, ⟨178, true, (167371/1000000)⟩, ⟨127, true, (68571/200000)⟩, ⟨37, true, (348713/1000000)⟩, ⟨27, true, (24393/125000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨179, true, (13089/100000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨236, true, (84807/500000)⟩, ⟨569, true, (1039/6250)⟩, ⟨469, true, (199591/1000000)⟩, ⟨356, true, (202799/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨147, true, (20859/200000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨345, false, (939/2000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨35, false, (8711/10000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨349, true, (26001340979/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 30, 33, 34, 35, 36, 38, 54, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [4, 53, 14, 10, 42], ⟨259, true, (257083/1000000)⟩⟩, ⟨.polynomial 5, [10, 58, 68, 59, 41], ⟨157, true, (113423/1000000)⟩⟩, ⟨.polynomial 8, [13, 53, 67, 60, 39], ⟨139, true, (44023/200000)⟩⟩, ⟨.polynomial 9, [71, 54, 68, 9, 40], ⟨149, true, (161623/1000000)⟩⟩, ⟨.polynomial 10, [11, 55, 69, 9, 41], ⟨189, true, (41363/250000)⟩⟩, ⟨.polynomial 15, [15, 77, 11, 82, 73, 78, 42], ⟨46, true, (128591/1000000)⟩⟩, ⟨.polynomial 59, [64, 76, 62, 20, 33, 77, 49], ⟨156, true, (29127/200000)⟩⟩, ⟨.polynomial 60, [23, 73, 34, 85, 80, 18, 44], ⟨36, true, (293/2000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (293/2000)⟩, ⟨156, true, (29127/200000)⟩, ⟨46, true, (128591/1000000)⟩, ⟨189, true, (41363/250000)⟩, ⟨149, true, (161623/1000000)⟩, ⟨139, true, (44023/200000)⟩, ⟨157, true, (113423/1000000)⟩, ⟨259, true, (257083/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [60, 24, 21, 71, 23, 65, 41], ⟨47, true, (44017/250000)⟩⟩, ⟨.polynomial 62, [77, 66, 38, 21, 27, 72, 43], ⟨247, true, (37903/250000)⟩⟩, ⟨.polynomial 16, [32, 73, 62, 68, 6, 67, 43], ⟨147, true, (27197/250000)⟩⟩, ⟨.polynomial 63, [62, 35, 76, 38, 10, 67, 48], ⟨369, true, (185791/1000000)⟩⟩, ⟨.polynomial 19, [24, 1, 69, 80, 79, 74, 44], ⟨237, true, (234963/1000000)⟩⟩, ⟨.polynomial 20, [80, 14, 63, 81, 21, 2, 45], ⟨278, true, (89233/500000)⟩⟩, ⟨.polynomial 64, [94, 39, 17, 87, 89, 41, 57], ⟨256, true, (92167/500000)⟩⟩, ⟨.polynomial 25, [78, 37, 73, 67, 77, 64, 47], ⟨379, true, (192851/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (192851/1000000)⟩, ⟨256, true, (92167/500000)⟩, ⟨278, true, (89233/500000)⟩, ⟨237, true, (234963/1000000)⟩, ⟨369, true, (185791/1000000)⟩, ⟨147, true, (27197/250000)⟩, ⟨247, true, (37903/250000)⟩, ⟨47, true, (44017/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [35, 16, 73], ⟨35, true, (267891/500000)⟩⟩, ⟨.polynomial 26, [9, 87, 5], ⟨39, true, (425291/1000000)⟩⟩, ⟨.polynomial 27, [12, 88, 44], ⟨49, true, (210591/500000)⟩⟩, ⟨.polynomial 29, [6, 86, 76], ⟨235, true, (420963/1000000)⟩⟩, ⟨.polynomial 32, [5, 86, 13], ⟨125, true, (422969/1000000)⟩⟩, ⟨.polynomial 33, [88, 7, 71], ⟨258, true, (182233/500000)⟩⟩, ⟨.polynomial 35, [79, 6, 71], ⟨359, true, (378851/1000000)⟩⟩, ⟨.polynomial 36, [78, 12, 21], ⟨145, true, (315211/1000000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (315211/1000000)⟩, ⟨359, true, (378851/1000000)⟩, ⟨258, true, (182233/500000)⟩, ⟨125, true, (422969/1000000)⟩, ⟨235, true, (420963/1000000)⟩, ⟨49, true, (210591/500000)⟩, ⟨39, true, (425291/1000000)⟩, ⟨35, true, (267891/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [22, 74, 41], ⟨158, true, (186897/500000)⟩⟩, ⟨.polynomial 66, [45, 46], ⟨267, true, (154397/1000000)⟩⟩, ⟨.polynomial 38, [6, 64], ⟨234, true, (137029/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (684789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 92, 98, 105, 11, 8, 5], ⟨356, true, (417239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [75, 93, 99, 106, 20, 19, 81], ⟨467, true, (4813/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [74, 86, 102, 22, 11, 89, 26], ⟨469, true, (212507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 87, 103, 23, 45, 8, 82], ⟨569, true, (170487/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (170487/1000000)⟩, ⟨469, true, (212507/1000000)⟩, ⟨467, true, (4813/40000)⟩, ⟨356, true, (417239/1000000)⟩, ⟨134, false, (684789/1000000)⟩, ⟨234, true, (137029/1000000)⟩, ⟨267, true, (154397/1000000)⟩, ⟨158, true, (186897/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 88, 104, 24, 45, 16, 54], ⟨679, true, (42247/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [74, 26, 105, 106, 113, 13, 44], ⟨236, true, (176953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [75, 27, 106, 107, 110, 12, 41], ⟨268, true, (167187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [75, 92, 102, 22, 39, 18], ⟨57, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [76, 93, 103, 23, 113, 28, 109], ⟨67, true, (49829/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [77, 94, 104, 24, 16, 95], ⟨157, true, (59331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [78, 95, 105, 25, 103, 35, 89], ⟨179, true, (2062/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [75, 86, 103, 105, 106, 1, 88], ⟨567, true, (97949/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (97949/1000000)⟩, ⟨179, true, (2062/15625)⟩, ⟨157, true, (59331/500000)⟩, ⟨67, true, (49829/500000)⟩, ⟨57, true, (47101/500000)⟩, ⟨268, true, (167187/1000000)⟩, ⟨236, true, (176953/1000000)⟩, ⟨679, true, (42247/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨567, true, (97949/1000000)⟩, ⟨179, true, (2062/15625)⟩, ⟨157, true, (59331/500000)⟩, ⟨67, true, (49829/500000)⟩, ⟨57, true, (47101/500000)⟩, ⟨268, true, (167187/1000000)⟩, ⟨236, true, (176953/1000000)⟩, ⟨679, true, (42247/250000)⟩, ⟨569, true, (170487/1000000)⟩, ⟨469, true, (212507/1000000)⟩, ⟨467, true, (4813/40000)⟩, ⟨356, true, (417239/1000000)⟩, ⟨134, false, (684789/1000000)⟩, ⟨234, true, (137029/1000000)⟩, ⟨267, true, (154397/1000000)⟩, ⟨158, true, (186897/500000)⟩, ⟨359, true, (378851/1000000)⟩, ⟨258, true, (182233/500000)⟩, ⟨125, true, (422969/1000000)⟩, ⟨235, true, (420963/1000000)⟩, ⟨39, true, (425291/1000000)⟩, ⟨35, true, (267891/500000)⟩, ⟨369, true, (185791/1000000)⟩, ⟨147, true, (27197/250000)⟩, ⟨47, true, (44017/250000)⟩, ⟨156, true, (29127/200000)⟩, ⟨46, true, (128591/1000000)⟩, ⟨189, true, (41363/250000)⟩, ⟨139, true, (44023/200000)⟩, ⟨148, true, (74613/500000)⟩, ⟨248, true, (93453/1000000)⟩, ⟨25, true, (221151/1000000)⟩, ⟨128, true, (34341/100000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨345, false, (939/2000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨35, false, (8711/10000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1061/2000)⟩, ⟨349, true, (26001340979/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 28, 29, 31, 33, 34, 35, 37, 41, 42, 44, 47, 61, 63, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [38, 2, 23, 60, 30, 17, 32], ⟨278, true, (301/1600)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [38, 55, 58, 61, 85, 32, 81], ⟨27, true, (197091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [39, 56, 59, 62, 81, 23, 22], ⟨37, true, (362629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [40, 57, 60, 63, 70, 66, 31], ⟨137, true, (13083/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [41, 58, 61, 64, 70, 15, 26], ⟨367, true, (240467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [42, 59, 62, 65, 41, 30, 57], ⟨167, true, (27939/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [43, 60, 63, 66, 35, 21, 33], ⟨178, true, (197519/1000000)⟩⟩, ⟨.polynomial 43, [4, 11, 69], ⟨35, true, (549831/1000000)⟩⟩]
def state15 : List Endpoint := [⟨35, true, (549831/1000000)⟩, ⟨178, true, (197519/1000000)⟩, ⟨167, true, (27939/250000)⟩, ⟨367, true, (240467/1000000)⟩, ⟨137, true, (13083/40000)⟩, ⟨37, true, (362629/1000000)⟩, ⟨27, true, (197091/1000000)⟩, ⟨278, true, (301/1600)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 67, [32, 12, 68], ⟨45, true, (36327/100000)⟩⟩, ⟨.polynomial 44, [35, 84, 18], ⟨49, true, (217049/500000)⟩⟩, ⟨.polynomial 45, [88, 85, 18], ⟨59, true, (356487/1000000)⟩⟩, ⟨.polynomial 46, [14, 86, 18], ⟨79, true, (180823/500000)⟩⟩, ⟨.polynomial 48, [18, 83, 73], ⟨123, true, (362953/1000000)⟩⟩, ⟨.polynomial 51, [85, 12, 68], ⟨258, true, (2993/8000)⟩⟩, ⟨.polynomial 68, [85, 28, 8], ⟨127, true, (359153/1000000)⟩⟩, ⟨.polynomial 52, [86, 20, 68], ⟨128, true, (353187/1000000)⟩⟩]
def state16 : List Endpoint := [⟨128, true, (353187/1000000)⟩, ⟨127, true, (359153/1000000)⟩, ⟨258, true, (2993/8000)⟩, ⟨123, true, (362953/1000000)⟩, ⟨79, true, (180823/500000)⟩, ⟨59, true, (356487/1000000)⟩, ⟨49, true, (217049/500000)⟩, ⟨45, true, (36327/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 69, [78, 12, 18], ⟨135, true, (538737/1000000)⟩⟩, ⟨.polynomial 70, [79, 12, 17], ⟨356, true, (53927/125000)⟩⟩, ⟨.polynomial 53, [78, 41, 20], ⟨145, true, (6409/20000)⟩⟩, ⟨.polynomial 71, [79, 29, 19], ⟨456, true, (155637/500000)⟩⟩, ⟨.polynomial 54, [22, 75, 13], ⟨158, true, (409181/1000000)⟩⟩, ⟨.polynomial 0, [106, 10, 101, 13, 69], ⟨25, true, (113379/500000)⟩⟩, ⟨.polynomial 55, [41, 50, 9, 38, 62], ⟨239, true, (264223/1000000)⟩⟩, ⟨.polynomial 56, [36, 52, 96, 88, 35], ⟨248, true, (24399/250000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (24399/250000)⟩, ⟨239, true, (264223/1000000)⟩, ⟨25, true, (113379/500000)⟩, ⟨158, true, (409181/1000000)⟩, ⟨456, true, (155637/500000)⟩, ⟨145, true, (6409/20000)⟩, ⟨356, true, (53927/125000)⟩, ⟨135, true, (538737/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [91, 83, 89, 5, 65], ⟨148, true, (75617/500000)⟩⟩, ⟨.polynomial 72, [3, 41, 14, 44, 75], ⟨259, true, (270893/1000000)⟩⟩, ⟨.polynomial 5, [44, 88, 98, 9, 72], ⟨157, true, (119687/1000000)⟩⟩, ⟨.polynomial 8, [14, 83, 97, 10, 70], ⟨139, true, (111869/500000)⟩⟩, ⟨.polynomial 9, [101, 84, 98, 9, 71], ⟨149, true, (165061/1000000)⟩⟩, ⟨.polynomial 10, [13, 85, 99, 8, 72], ⟨189, true, (22337/125000)⟩⟩, ⟨.polynomial 59, [13, 105, 91, 19, 12, 106, 78], ⟨156, true, (29993/200000)⟩⟩, ⟨.polynomial 60, [23, 102, 13, 114, 109, 18, 74], ⟨36, true, (151957/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (151957/1000000)⟩, ⟨156, true, (29993/200000)⟩, ⟨189, true, (22337/125000)⟩, ⟨149, true, (165061/1000000)⟩, ⟨139, true, (111869/500000)⟩, ⟨157, true, (119687/1000000)⟩, ⟨259, true, (270893/1000000)⟩, ⟨148, true, (75617/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨36, true, (151957/1000000)⟩, ⟨156, true, (29993/200000)⟩, ⟨189, true, (22337/125000)⟩, ⟨149, true, (165061/1000000)⟩, ⟨139, true, (111869/500000)⟩, ⟨157, true, (119687/1000000)⟩, ⟨259, true, (270893/1000000)⟩, ⟨148, true, (75617/500000)⟩, ⟨248, true, (24399/250000)⟩, ⟨239, true, (264223/1000000)⟩, ⟨25, true, (113379/500000)⟩, ⟨456, true, (155637/500000)⟩, ⟨356, true, (53927/125000)⟩, ⟨135, true, (538737/1000000)⟩, ⟨128, true, (353187/1000000)⟩, ⟨127, true, (359153/1000000)⟩, ⟨258, true, (2993/8000)⟩, ⟨123, true, (362953/1000000)⟩, ⟨79, true, (180823/500000)⟩, ⟨59, true, (356487/1000000)⟩, ⟨49, true, (217049/500000)⟩, ⟨45, true, (36327/100000)⟩, ⟨35, true, (549831/1000000)⟩, ⟨178, true, (197519/1000000)⟩, ⟨137, true, (13083/40000)⟩, ⟨37, true, (362629/1000000)⟩, ⟨27, true, (197091/1000000)⟩, ⟨179, true, (2062/15625)⟩, ⟨236, true, (176953/1000000)⟩, ⟨569, true, (170487/1000000)⟩, ⟨469, true, (212507/1000000)⟩, ⟨235, true, (420963/1000000)⟩, ⟨39, true, (425291/1000000)⟩, ⟨147, true, (27197/250000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (26001340979/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 33, 38, 40, 41, 51, 52, 55, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 73, [21, 69, 11, 81, 76, 71, 43], ⟨46, true, (66319/500000)⟩⟩, ⟨.polynomial 61, [57, 23, 19, 67, 21, 62, 41], ⟨47, true, (184961/1000000)⟩⟩, ⟨.polynomial 62, [73, 63, 35, 33, 17, 68, 43], ⟨247, true, (79483/500000)⟩⟩, ⟨.polynomial 16, [30, 69, 59, 16, 6, 64, 43], ⟨147, true, (110429/1000000)⟩⟩, ⟨.polynomial 63, [59, 32, 72, 16, 10, 64, 47], ⟨369, true, (98469/500000)⟩⟩, ⟨.polynomial 19, [36, 1, 66, 76, 75, 70, 44], ⟨237, true, (60181/250000)⟩⟩, ⟨.polynomial 64, [89, 35, 15, 82, 84, 18, 54], ⟨256, true, (195443/1000000)⟩⟩, ⟨.polynomial 74, [90, 60, 39, 77, 85, 68, 52], ⟨57, true, (3969/40000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (3969/40000)⟩, ⟨256, true, (195443/1000000)⟩, ⟨237, true, (60181/250000)⟩, ⟨369, true, (98469/500000)⟩, ⟨147, true, (110429/1000000)⟩, ⟨247, true, (79483/500000)⟩, ⟨47, true, (184961/1000000)⟩, ⟨46, true, (66319/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [74, 35, 21, 64, 73, 61, 47], ⟨379, true, (48619/250000)⟩⟩, ⟨.polynomial 65, [34, 1, 70], ⟨35, true, (277427/500000)⟩⟩, ⟨.polynomial 26, [10, 83, 5], ⟨39, true, (88379/200000)⟩⟩, ⟨.polynomial 75, [9, 3, 70], ⟨45, true, (188593/500000)⟩⟩, ⟨.polynomial 27, [11, 85, 42], ⟨49, true, (87629/200000)⟩⟩, ⟨.polynomial 29, [7, 83, 74], ⟨235, true, (106681/250000)⟩⟩, ⟨.polynomial 31, [11, 84, 73], ⟨245, true, (172483/500000)⟩⟩, ⟨.polynomial 32, [8, 84, 16], ⟨125, true, (54801/125000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (54801/125000)⟩, ⟨245, true, (172483/500000)⟩, ⟨235, true, (106681/250000)⟩, ⟨49, true, (87629/200000)⟩, ⟨45, true, (188593/500000)⟩, ⟨39, true, (88379/200000)⟩, ⟨35, true, (277427/500000)⟩, ⟨379, true, (48619/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 76, [77, 40, 21], ⟨135, true, (269881/500000)⟩⟩, ⟨.polynomial 35, [78, 8, 70], ⟨359, true, (95119/250000)⟩⟩, ⟨.polynomial 36, [77, 14, 23], ⟨145, true, (80779/250000)⟩⟩, ⟨.polynomial 37, [24, 73, 42], ⟨158, true, (205103/500000)⟩⟩, ⟨.polynomial 66, [46, 54], ⟨267, true, (77969/500000)⟩⟩, ⟨.polynomial 38, [7, 65], ⟨234, true, (17363/125000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (169221/250000)⟩⟩, ⟨.polynomial 77, [6], ⟨345, false, (230119/500000)⟩⟩]
def state21 : List Endpoint := [⟨345, false, (230119/500000)⟩, ⟨134, false, (169221/250000)⟩, ⟨234, true, (17363/125000)⟩, ⟨267, true, (77969/500000)⟩, ⟨158, true, (205103/500000)⟩, ⟨145, true, (80779/250000)⟩, ⟨359, true, (95119/250000)⟩, ⟨135, true, (269881/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [74, 91, 97, 104, 22, 21, 80], ⟨467, true, (61729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [74, 85, 100, 25, 12, 87, 28], ⟨469, true, (217379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 86, 101, 26, 45, 8, 81], ⟨569, true, (85661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 87, 102, 27, 45, 18, 54], ⟨679, true, (173503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [75, 29, 103, 104, 111, 14, 45], ⟨236, true, (35763/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [76, 30, 104, 105, 108, 45, 43], ⟨268, true, (3399/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [76, 91, 100, 24, 110, 30, 106], ⟨67, true, (100337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [77, 92, 101, 25, 15, 14], ⟨157, true, (15217/125000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (15217/125000)⟩, ⟨67, true, (100337/1000000)⟩, ⟨268, true, (3399/20000)⟩, ⟨236, true, (35763/200000)⟩, ⟨679, true, (173503/1000000)⟩, ⟨569, true, (85661/500000)⟩, ⟨469, true, (217379/1000000)⟩, ⟨467, true, (61729/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [78, 93, 102, 26, 100, 36, 87], ⟨179, true, (132419/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [75, 84, 100, 102, 103, 1, 86], ⟨567, true, (49271/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [73, 2, 30, 93, 42, 50, 48], ⟨278, true, (195101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [73, 88, 91, 94, 117, 45, 113], ⟨27, true, (24777/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [74, 89, 92, 95, 113, 26, 25], ⟨37, true, (46223/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [75, 90, 93, 96, 102, 20, 41], ⟨137, true, (165551/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [76, 91, 94, 97, 102, 50, 33], ⟨367, true, (124993/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [77, 92, 95, 98, 76, 40, 90], ⟨167, true, (7039/62500)⟩⟩]
def state23 : List Endpoint := [⟨167, true, (7039/62500)⟩, ⟨367, true, (124993/500000)⟩, ⟨137, true, (165551/500000)⟩, ⟨37, true, (46223/125000)⟩, ⟨27, true, (24777/125000)⟩, ⟨278, true, (195101/1000000)⟩, ⟨567, true, (49271/500000)⟩, ⟨179, true, (132419/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨167, true, (7039/62500)⟩, ⟨367, true, (124993/500000)⟩, ⟨137, true, (165551/500000)⟩, ⟨37, true, (46223/125000)⟩, ⟨27, true, (24777/125000)⟩, ⟨278, true, (195101/1000000)⟩, ⟨567, true, (49271/500000)⟩, ⟨179, true, (132419/1000000)⟩, ⟨157, true, (15217/125000)⟩, ⟨67, true, (100337/1000000)⟩, ⟨268, true, (3399/20000)⟩, ⟨236, true, (35763/200000)⟩, ⟨679, true, (173503/1000000)⟩, ⟨569, true, (85661/500000)⟩, ⟨469, true, (217379/1000000)⟩, ⟨467, true, (61729/500000)⟩, ⟨345, false, (230119/500000)⟩, ⟨134, false, (169221/250000)⟩, ⟨234, true, (17363/125000)⟩, ⟨267, true, (77969/500000)⟩, ⟨158, true, (205103/500000)⟩, ⟨359, true, (95119/250000)⟩, ⟨125, true, (54801/125000)⟩, ⟨245, true, (172483/500000)⟩, ⟨235, true, (106681/250000)⟩, ⟨45, true, (188593/500000)⟩, ⟨39, true, (88379/200000)⟩, ⟨57, true, (3969/40000)⟩, ⟨147, true, (110429/1000000)⟩, ⟨46, true, (66319/500000)⟩, ⟨189, true, (22337/125000)⟩, ⟨149, true, (165061/1000000)⟩, ⟨139, true, (111869/500000)⟩, ⟨148, true, (75617/500000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 32, 36, 39, 42, 43, 44, 47, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [38, 53, 56, 59, 33, 20, 30], ⟨178, true, (5217/25000)⟩⟩, ⟨.polynomial 43, [4, 28, 62], ⟨35, true, (562009/1000000)⟩⟩, ⟨.polynomial 44, [31, 74, 16], ⟨49, true, (443017/1000000)⟩⟩, ⟨.polynomial 45, [78, 75, 16], ⟨59, true, (178661/500000)⟩⟩, ⟨.polynomial 46, [13, 76, 16], ⟨79, true, (9171/25000)⟩⟩, ⟨.polynomial 48, [16, 73, 65], ⟨123, true, (72963/200000)⟩⟩, ⟨.polynomial 51, [75, 11, 60], ⟨258, true, (381101/1000000)⟩⟩, ⟨.polynomial 68, [75, 26, 7], ⟨127, true, (180781/500000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (180781/500000)⟩, ⟨258, true, (381101/1000000)⟩, ⟨123, true, (72963/200000)⟩, ⟨79, true, (9171/25000)⟩, ⟨59, true, (178661/500000)⟩, ⟨49, true, (443017/1000000)⟩, ⟨35, true, (562009/1000000)⟩, ⟨178, true, (5217/25000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [76, 18, 60], ⟨128, true, (7119/20000)⟩⟩, ⟨.polynomial 69, [70, 11, 17], ⟨135, true, (272919/500000)⟩⟩, ⟨.polynomial 70, [71, 11, 16], ⟨356, true, (55191/125000)⟩⟩, ⟨.polynomial 53, [70, 39, 19], ⟨145, true, (65033/200000)⟩⟩, ⟨.polynomial 71, [71, 27, 18], ⟨456, true, (63/200)⟩⟩, ⟨.polynomial 54, [21, 67, 12], ⟨158, true, (52927/125000)⟩⟩, ⟨.polynomial 0, [96, 10, 91, 12, 62], ⟨25, true, (230983/1000000)⟩⟩, ⟨.polynomial 55, [39, 47, 9, 36, 56], ⟨239, true, (16809/62500)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (16809/62500)⟩, ⟨25, true, (230983/1000000)⟩, ⟨158, true, (52927/125000)⟩, ⟨456, true, (63/200)⟩, ⟨145, true, (65033/200000)⟩, ⟨356, true, (55191/125000)⟩, ⟨135, true, (272919/500000)⟩, ⟨128, true, (7119/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [34, 49, 86, 78, 33], ⟨248, true, (49781/500000)⟩⟩, ⟨.polynomial 3, [81, 75, 79, 5, 33], ⟨148, true, (15523/100000)⟩⟩, ⟨.polynomial 78, [83, 49, 82, 75, 57], ⟨349, true, (130067/500000)⟩⟩, ⟨.polynomial 5, [41, 80, 88, 9, 65], ⟨157, true, (30623/250000)⟩⟩, ⟨.polynomial 79, [43, 75, 42, 77, 59], ⟨259, true, (138607/500000)⟩⟩, ⟨.polynomial 8, [15, 76, 88, 11, 64], ⟨139, true, (226357/1000000)⟩⟩, ⟨.polynomial 9, [92, 77, 89, 10, 65], ⟨149, true, (8333/50000)⟩⟩, ⟨.polynomial 10, [14, 78, 90, 9, 66], ⟨189, true, (45959/250000)⟩⟩]
def state26 : List Endpoint := [⟨189, true, (45959/250000)⟩, ⟨149, true, (8333/50000)⟩, ⟨139, true, (226357/1000000)⟩, ⟨259, true, (138607/500000)⟩, ⟨157, true, (30623/250000)⟩, ⟨349, true, (130067/500000)⟩, ⟨148, true, (15523/100000)⟩, ⟨248, true, (49781/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [51, 80, 19, 83, 59], ⟨579, true, (93647/1000000)⟩⟩, ⟨.polynomial 59, [15, 97, 85, 21, 14, 98, 73], ⟨156, true, (30401/200000)⟩⟩, ⟨.polynomial 60, [24, 94, 15, 106, 101, 20, 69], ⟨36, true, (2417/15625)⟩⟩, ⟨.polynomial 73, [52, 95, 14, 107, 102, 97, 70], ⟨46, true, (134633/1000000)⟩⟩, ⟨.polynomial 61, [84, 26, 23, 93, 25, 89, 68], ⟨47, true, (37697/200000)⟩⟩, ⟨.polynomial 62, [99, 90, 57, 53, 21, 94, 70], ⟨247, true, (80423/500000)⟩⟩, ⟨.polynomial 16, [37, 95, 86, 20, 7, 91, 70], ⟨147, true, (11159/100000)⟩⟩, ⟨.polynomial 63, [86, 42, 98, 20, 10, 91, 74], ⟨369, true, (50323/250000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (50323/250000)⟩, ⟨147, true, (11159/100000)⟩, ⟨247, true, (80423/500000)⟩, ⟨47, true, (37697/200000)⟩, ⟨46, true, (134633/1000000)⟩, ⟨36, true, (2417/15625)⟩, ⟨156, true, (30401/200000)⟩, ⟨579, true, (93647/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨369, true, (50323/250000)⟩, ⟨147, true, (11159/100000)⟩, ⟨247, true, (80423/500000)⟩, ⟨47, true, (37697/200000)⟩, ⟨46, true, (134633/1000000)⟩, ⟨36, true, (2417/15625)⟩, ⟨156, true, (30401/200000)⟩, ⟨579, true, (93647/1000000)⟩, ⟨189, true, (45959/250000)⟩, ⟨149, true, (8333/50000)⟩, ⟨139, true, (226357/1000000)⟩, ⟨157, true, (30623/250000)⟩, ⟨349, true, (130067/500000)⟩, ⟨148, true, (15523/100000)⟩, ⟨248, true, (49781/500000)⟩, ⟨239, true, (16809/62500)⟩, ⟨25, true, (230983/1000000)⟩, ⟨356, true, (55191/125000)⟩, ⟨135, true, (272919/500000)⟩, ⟨128, true, (7119/20000)⟩, ⟨258, true, (381101/1000000)⟩, ⟨123, true, (72963/200000)⟩, ⟨79, true, (9171/25000)⟩, ⟨59, true, (178661/500000)⟩, ⟨178, true, (5217/25000)⟩, ⟨137, true, (165551/500000)⟩, ⟨37, true, (46223/125000)⟩, ⟨27, true, (24777/125000)⟩, ⟨179, true, (132419/1000000)⟩, ⟨569, true, (85661/500000)⟩, ⟨469, true, (217379/1000000)⟩, ⟨235, true, (106681/250000)⟩, ⟨39, true, (88379/200000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23, 25, 26, 27, 28, 31, 34, 35, 36, 39, 45, 46, 56, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [31, 1, 58, 67, 66, 61, 38], ⟨237, true, (60689/250000)⟩⟩, ⟨.polynomial 64, [80, 30, 16, 73, 75, 18, 48], ⟨256, true, (199501/1000000)⟩⟩, ⟨.polynomial 74, [81, 9, 34, 68, 76, 60, 46], ⟨57, true, (25343/250000)⟩⟩, ⟨.polynomial 25, [65, 31, 21, 57, 64, 10, 41], ⟨379, true, (196281/1000000)⟩⟩, ⟨.polynomial 65, [30, 1, 62], ⟨35, true, (141039/250000)⟩⟩, ⟨.polynomial 26, [10, 74, 5], ⟨39, true, (22449/50000)⟩⟩, ⟨.polynomial 75, [9, 3, 62], ⟨45, true, (382857/1000000)⟩⟩, ⟨.polynomial 27, [11, 76, 37], ⟨49, true, (111253/250000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (111253/250000)⟩, ⟨45, true, (382857/1000000)⟩, ⟨39, true, (22449/50000)⟩, ⟨35, true, (141039/250000)⟩, ⟨379, true, (196281/1000000)⟩, ⟨57, true, (25343/250000)⟩, ⟨256, true, (199501/1000000)⟩, ⟨237, true, (60689/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [7, 74, 66], ⟨235, true, (107189/250000)⟩⟩, ⟨.polynomial 31, [11, 75, 65], ⟨245, true, (173423/500000)⟩⟩, ⟨.polynomial 32, [8, 75, 16], ⟨125, true, (222253/500000)⟩⟩, ⟨.polynomial 76, [69, 36, 22], ⟨135, true, (273297/500000)⟩⟩, ⟨.polynomial 35, [70, 8, 19], ⟨359, true, (23933/62500)⟩⟩, ⟨.polynomial 36, [69, 14, 24], ⟨145, true, (163541/500000)⟩⟩, ⟨.polynomial 81, [70, 68, 21], ⟨459, true, (279647/1000000)⟩⟩, ⟨.polynomial 37, [26, 67, 39], ⟨158, true, (106043/250000)⟩⟩]
def state29 : List Endpoint := [⟨158, true, (106043/250000)⟩, ⟨459, true, (279647/1000000)⟩, ⟨145, true, (163541/500000)⟩, ⟨359, true, (23933/62500)⟩, ⟨135, true, (273297/500000)⟩, ⟨125, true, (222253/500000)⟩, ⟨245, true, (173423/500000)⟩, ⟨235, true, (107189/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [43, 49], ⟨267, true, (39207/250000)⟩⟩, ⟨.polynomial 38, [8, 60], ⟨234, true, (27913/200000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (336459/500000)⟩⟩, ⟨.polynomial 77, [7], ⟨345, false, (226703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [69, 83, 89, 96, 23, 22, 74], ⟨467, true, (249/2000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 78, 92, 26, 13, 33, 30], ⟨469, true, (54879/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [70, 79, 93, 27, 45, 9, 75], ⟨569, true, (171789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 80, 94, 28, 45, 19, 51], ⟨679, true, (174821/1000000)⟩⟩]
def state30 : List Endpoint := [⟨679, true, (174821/1000000)⟩, ⟨569, true, (171789/1000000)⟩, ⟨469, true, (54879/250000)⟩, ⟨467, true, (249/2000)⟩, ⟨345, false, (226703/500000)⟩, ⟨134, false, (336459/500000)⟩, ⟨234, true, (27913/200000)⟩, ⟨267, true, (39207/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 30, 95, 96, 103, 15, 45], ⟨236, true, (179369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [71, 31, 96, 97, 100, 45, 44], ⟨268, true, (85667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [71, 84, 92, 25, 102, 31, 98], ⟨67, true, (100677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [72, 85, 93, 26, 16, 15], ⟨157, true, (24669/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 86, 94, 27, 92, 38, 81], ⟨179, true, (16593/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [70, 79, 92, 94, 95, 1, 36], ⟨567, true, (98977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [68, 2, 31, 86, 44, 50, 49], ⟨278, true, (9939/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [68, 38, 85, 87, 109, 47, 105], ⟨27, true, (199063/1000000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (199063/1000000)⟩, ⟨278, true, (9939/50000)⟩, ⟨567, true, (98977/1000000)⟩, ⟨179, true, (16593/125000)⟩, ⟨157, true, (24669/200000)⟩, ⟨67, true, (100677/1000000)⟩, ⟨268, true, (85667/500000)⟩, ⟨236, true, (179369/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [69, 39, 86, 88, 105, 27, 26], ⟨37, true, (373071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [70, 40, 87, 89, 94, 21, 43], ⟨137, true, (334343/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [71, 41, 88, 90, 94, 51, 34], ⟨367, true, (127329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [72, 42, 89, 91, 71, 41, 85], ⟨167, true, (11309/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [73, 43, 90, 92, 49, 20, 44], ⟨178, true, (42981/200000)⟩⟩, ⟨.polynomial 43, [4, 34, 95], ⟨35, true, (567443/1000000)⟩⟩, ⟨.polynomial 44, [42, 107, 16], ⟨49, true, (447149/1000000)⟩⟩, ⟨.polynomial 45, [111, 108, 16], ⟨59, true, (357789/1000000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (357789/1000000)⟩, ⟨49, true, (447149/1000000)⟩, ⟨35, true, (567443/1000000)⟩, ⟨178, true, (42981/200000)⟩, ⟨167, true, (11309/100000)⟩, ⟨367, true, (127329/500000)⟩, ⟨137, true, (334343/1000000)⟩, ⟨37, true, (373071/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨59, true, (357789/1000000)⟩, ⟨49, true, (447149/1000000)⟩, ⟨35, true, (567443/1000000)⟩, ⟨178, true, (42981/200000)⟩, ⟨167, true, (11309/100000)⟩, ⟨367, true, (127329/500000)⟩, ⟨137, true, (334343/1000000)⟩, ⟨37, true, (373071/1000000)⟩, ⟨27, true, (199063/1000000)⟩, ⟨278, true, (9939/50000)⟩, ⟨567, true, (98977/1000000)⟩, ⟨179, true, (16593/125000)⟩, ⟨157, true, (24669/200000)⟩, ⟨67, true, (100677/1000000)⟩, ⟨268, true, (85667/500000)⟩, ⟨236, true, (179369/1000000)⟩, ⟨679, true, (174821/1000000)⟩, ⟨569, true, (171789/1000000)⟩, ⟨469, true, (54879/250000)⟩, ⟨467, true, (249/2000)⟩, ⟨345, false, (226703/500000)⟩, ⟨134, false, (336459/500000)⟩, ⟨234, true, (27913/200000)⟩, ⟨267, true, (39207/250000)⟩, ⟨459, true, (279647/1000000)⟩, ⟨359, true, (23933/62500)⟩, ⟨125, true, (222253/500000)⟩, ⟨245, true, (173423/500000)⟩, ⟨235, true, (107189/250000)⟩, ⟨45, true, (382857/1000000)⟩, ⟨39, true, (22449/50000)⟩, ⟨57, true, (25343/250000)⟩, ⟨147, true, (11159/100000)⟩, ⟨149, true, (8333/50000)⟩, ⟨139, true, (226357/1000000)⟩, ⟨148, true, (15523/100000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 33, 34, 37, 41, 49, 50, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [13, 72, 16], ⟨79, true, (184249/500000)⟩⟩, ⟨.polynomial 48, [16, 69, 61], ⟨123, true, (365369/1000000)⟩⟩, ⟨.polynomial 51, [71, 11, 57], ⟨258, true, (19239/50000)⟩⟩, ⟨.polynomial 68, [71, 26, 7], ⟨127, true, (181459/500000)⟩⟩, ⟨.polynomial 52, [72, 18, 58], ⟨128, true, (178667/500000)⟩⟩, ⟨.polynomial 69, [66, 11, 17], ⟨135, true, (17209/31250)⟩⟩, ⟨.polynomial 70, [67, 11, 16], ⟨356, true, (89327/200000)⟩⟩, ⟨.polynomial 53, [66, 39, 19], ⟨145, true, (65587/200000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (65587/200000)⟩, ⟨356, true, (89327/200000)⟩, ⟨135, true, (17209/31250)⟩, ⟨128, true, (178667/500000)⟩, ⟨127, true, (181459/500000)⟩, ⟨258, true, (19239/50000)⟩, ⟨123, true, (365369/1000000)⟩, ⟨79, true, (184249/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [67, 27, 18], ⟨456, true, (316477/1000000)⟩⟩, ⟨.polynomial 54, [21, 64, 12], ⟨158, true, (69/160)⟩⟩, ⟨.polynomial 0, [92, 10, 87, 12, 60], ⟨25, true, (116439/500000)⟩⟩, ⟨.polynomial 55, [39, 45, 9, 36, 54], ⟨239, true, (136013/500000)⟩⟩, ⟨.polynomial 56, [34, 47, 82, 74, 33], ⟨248, true, (50563/500000)⟩⟩, ⟨.polynomial 3, [77, 71, 75, 5, 33], ⟨148, true, (158137/1000000)⟩⟩, ⟨.polynomial 78, [79, 47, 78, 38, 55], ⟨349, true, (130509/500000)⟩⟩, ⟨.polynomial 5, [41, 76, 84, 9, 63], ⟨157, true, (24771/200000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (24771/200000)⟩, ⟨349, true, (130509/500000)⟩, ⟨148, true, (158137/1000000)⟩, ⟨248, true, (50563/500000)⟩, ⟨239, true, (136013/500000)⟩, ⟨25, true, (116439/500000)⟩, ⟨158, true, (69/160)⟩, ⟨456, true, (316477/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [43, 72, 42, 40, 57], ⟨259, true, (281099/1000000)⟩⟩, ⟨.polynomial 8, [15, 73, 84, 11, 62], ⟨139, true, (7127/31250)⟩⟩, ⟨.polynomial 9, [88, 74, 85, 10, 63], ⟨149, true, (167599/1000000)⟩⟩, ⟨.polynomial 10, [14, 75, 86, 9, 64], ⟨189, true, (3733/20000)⟩⟩, ⟨.polynomial 80, [51, 77, 19, 79, 57], ⟨579, true, (23603/250000)⟩⟩, ⟨.polynomial 59, [15, 93, 81, 21, 14, 94, 71], ⟨156, true, (153183/1000000)⟩⟩, ⟨.polynomial 60, [24, 90, 15, 102, 97, 20, 67], ⟨36, true, (77971/500000)⟩⟩, ⟨.polynomial 73, [52, 91, 14, 103, 98, 93, 68], ⟨46, true, (135441/1000000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (135441/1000000)⟩, ⟨36, true, (77971/500000)⟩, ⟨156, true, (153183/1000000)⟩, ⟨579, true, (23603/250000)⟩, ⟨189, true, (3733/20000)⟩, ⟨149, true, (167599/1000000)⟩, ⟨139, true, (7127/31250)⟩, ⟨259, true, (281099/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 61, [81, 26, 23, 89, 25, 85, 66], ⟨47, true, (94981/500000)⟩⟩, ⟨.polynomial 62, [95, 86, 57, 53, 21, 90, 68], ⟨247, true, (259/1600)⟩⟩, ⟨.polynomial 16, [37, 91, 83, 20, 7, 87, 68], ⟨147, true, (112367/1000000)⟩⟩, ⟨.polynomial 63, [83, 42, 94, 20, 10, 87, 72], ⟨369, true, (101763/500000)⟩⟩, ⟨.polynomial 19, [56, 1, 89, 98, 97, 92, 69], ⟨237, true, (243761/1000000)⟩⟩, ⟨.polynomial 64, [111, 46, 17, 104, 106, 22, 79], ⟨256, true, (100817/500000)⟩⟩, ⟨.polynomial 74, [112, 9, 60, 99, 107, 91, 77], ⟨57, true, (102349/1000000)⟩⟩, ⟨.polynomial 25, [96, 42, 25, 88, 95, 10, 72], ⟨379, true, (7911/40000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (7911/40000)⟩, ⟨57, true, (102349/1000000)⟩, ⟨256, true, (100817/500000)⟩, ⟨237, true, (243761/1000000)⟩, ⟨369, true, (101763/500000)⟩, ⟨147, true, (112367/1000000)⟩, ⟨247, true, (259/1600)⟩, ⟨47, true, (94981/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨379, true, (7911/40000)⟩, ⟨57, true, (102349/1000000)⟩, ⟨256, true, (100817/500000)⟩, ⟨237, true, (243761/1000000)⟩, ⟨369, true, (101763/500000)⟩, ⟨147, true, (112367/1000000)⟩, ⟨247, true, (259/1600)⟩, ⟨47, true, (94981/500000)⟩, ⟨46, true, (135441/1000000)⟩, ⟨36, true, (77971/500000)⟩, ⟨156, true, (153183/1000000)⟩, ⟨579, true, (23603/250000)⟩, ⟨189, true, (3733/20000)⟩, ⟨149, true, (167599/1000000)⟩, ⟨139, true, (7127/31250)⟩, ⟨157, true, (24771/200000)⟩, ⟨349, true, (130509/500000)⟩, ⟨148, true, (158137/1000000)⟩, ⟨248, true, (50563/500000)⟩, ⟨25, true, (116439/500000)⟩, ⟨356, true, (89327/200000)⟩, ⟨128, true, (178667/500000)⟩, ⟨258, true, (19239/50000)⟩, ⟨123, true, (365369/1000000)⟩, ⟨79, true, (184249/500000)⟩, ⟨59, true, (357789/1000000)⟩, ⟨178, true, (42981/200000)⟩, ⟨137, true, (334343/1000000)⟩, ⟨37, true, (373071/1000000)⟩, ⟨27, true, (199063/1000000)⟩, ⟨179, true, (16593/125000)⟩, ⟨469, true, (54879/250000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 25, 27, 29, 30, 31, 32, 35, 38, 39, 40, 43, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [28, 1, 57], ⟨35, true, (28421/50000)⟩⟩, ⟨.polynomial 26, [10, 69, 5], ⟨39, true, (113117/250000)⟩⟩, ⟨.polynomial 75, [9, 3, 57], ⟨45, true, (385311/1000000)⟩⟩, ⟨.polynomial 27, [11, 71, 34], ⟨49, true, (447957/1000000)⟩⟩, ⟨.polynomial 29, [7, 69, 61], ⟨235, true, (429761/1000000)⟩⟩, ⟨.polynomial 31, [11, 70, 60], ⟨245, true, (2783/8000)⟩⟩, ⟨.polynomial 32, [8, 70, 16], ⟨125, true, (447817/1000000)⟩⟩, ⟨.polynomial 76, [64, 34, 22], ⟨135, true, (275599/500000)⟩⟩]
def state37 : List Endpoint := [⟨135, true, (275599/500000)⟩, ⟨125, true, (447817/1000000)⟩, ⟨245, true, (2783/8000)⟩, ⟨235, true, (429761/1000000)⟩, ⟨49, true, (447957/1000000)⟩, ⟨45, true, (385311/1000000)⟩, ⟨39, true, (113117/250000)⟩, ⟨35, true, (28421/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 35, [65, 8, 19], ⟨359, true, (385187/1000000)⟩⟩, ⟨.polynomial 36, [64, 14, 24], ⟨145, true, (164611/500000)⟩⟩, ⟨.polynomial 81, [65, 63, 21], ⟨459, true, (70103/250000)⟩⟩, ⟨.polynomial 37, [26, 62, 37], ⟨158, true, (5397/12500)⟩⟩, ⟨.polynomial 66, [41, 44], ⟨267, true, (78749/500000)⟩⟩, ⟨.polynomial 38, [8, 55], ⟨234, true, (34973/250000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (335389/500000)⟩⟩, ⟨.polynomial 77, [7], ⟨345, false, (224401/500000)⟩⟩]
def state38 : List Endpoint := [⟨345, false, (224401/500000)⟩, ⟨134, false, (335389/500000)⟩, ⟨234, true, (34973/250000)⟩, ⟨267, true, (78749/500000)⟩, ⟨158, true, (5397/12500)⟩, ⟨459, true, (70103/250000)⟩, ⟨145, true, (164611/500000)⟩, ⟨359, true, (385187/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [64, 78, 84, 91, 23, 22, 69], ⟨467, true, (15623/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 73, 87, 26, 13, 33, 30], ⟨469, true, (220733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [65, 74, 88, 27, 43, 9, 70], ⟨569, true, (10761/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 75, 89, 28, 43, 19, 49], ⟨679, true, (87751/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 30, 90, 91, 98, 15, 43], ⟨236, true, (17959/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [66, 31, 91, 92, 95, 43, 42], ⟨268, true, (86027/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 79, 87, 25, 97, 31, 93], ⟨67, true, (100833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [67, 80, 88, 26, 16, 15], ⟨157, true, (12433/100000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (12433/100000)⟩, ⟨67, true, (100833/1000000)⟩, ⟨268, true, (86027/500000)⟩, ⟨236, true, (17959/100000)⟩, ⟨679, true, (87751/500000)⟩, ⟨569, true, (10761/62500)⟩, ⟨469, true, (220733/1000000)⟩, ⟨467, true, (15623/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 81, 89, 27, 87, 38, 76], ⟨179, true, (132957/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 74, 87, 89, 90, 1, 36], ⟨567, true, (49657/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [63, 2, 31, 81, 44, 48, 47], ⟨278, true, (100567/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [63, 38, 80, 82, 104, 46, 100], ⟨27, true, (199443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [64, 39, 81, 83, 100, 27, 26], ⟨37, true, (187313/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [65, 40, 82, 84, 89, 21, 43], ⟨137, true, (336641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [66, 41, 83, 85, 89, 50, 34], ⟨367, true, (51411/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [67, 42, 84, 86, 66, 41, 80], ⟨167, true, (56697/500000)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (56697/500000)⟩, ⟨367, true, (51411/200000)⟩, ⟨137, true, (336641/1000000)⟩, ⟨37, true, (187313/500000)⟩, ⟨27, true, (199443/1000000)⟩, ⟨278, true, (100567/500000)⟩, ⟨567, true, (49657/500000)⟩, ⟨179, true, (132957/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [68, 43, 85, 87, 49, 20, 44], ⟨178, true, (218733/1000000)⟩⟩, ⟨.polynomial 43, [4, 34, 90], ⟨35, true, (22799/40000)⟩⟩, ⟨.polynomial 44, [42, 102, 16], ⟨49, true, (224587/500000)⟩⟩, ⟨.polynomial 45, [106, 103, 16], ⟨59, true, (11193/31250)⟩⟩, ⟨.polynomial 46, [13, 104, 16], ⟨79, true, (73867/200000)⟩⟩, ⟨.polynomial 48, [16, 101, 93], ⟨123, true, (36559/100000)⟩⟩, ⟨.polynomial 51, [103, 11, 89], ⟨258, true, (193567/500000)⟩⟩, ⟨.polynomial 68, [103, 26, 7], ⟨127, true, (90973/250000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (90973/250000)⟩, ⟨258, true, (193567/500000)⟩, ⟨123, true, (36559/100000)⟩, ⟨79, true, (73867/200000)⟩, ⟨59, true, (11193/31250)⟩, ⟨49, true, (224587/500000)⟩, ⟨35, true, (22799/40000)⟩, ⟨178, true, (218733/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (90973/250000)⟩, ⟨258, true, (193567/500000)⟩, ⟨123, true, (36559/100000)⟩, ⟨79, true, (73867/200000)⟩, ⟨59, true, (11193/31250)⟩, ⟨49, true, (224587/500000)⟩, ⟨35, true, (22799/40000)⟩, ⟨178, true, (218733/1000000)⟩, ⟨367, true, (51411/200000)⟩, ⟨137, true, (336641/1000000)⟩, ⟨37, true, (187313/500000)⟩, ⟨27, true, (199443/1000000)⟩, ⟨567, true, (49657/500000)⟩, ⟨179, true, (132957/1000000)⟩, ⟨157, true, (12433/100000)⟩, ⟨268, true, (86027/500000)⟩, ⟨236, true, (17959/100000)⟩, ⟨569, true, (10761/62500)⟩, ⟨469, true, (220733/1000000)⟩, ⟨467, true, (15623/125000)⟩, ⟨345, false, (224401/500000)⟩, ⟨134, false, (335389/500000)⟩, ⟨234, true, (34973/250000)⟩, ⟨459, true, (70103/250000)⟩, ⟨359, true, (385187/1000000)⟩, ⟨125, true, (447817/1000000)⟩, ⟨245, true, (2783/8000)⟩, ⟨235, true, (429761/1000000)⟩, ⟨45, true, (385311/1000000)⟩, ⟨39, true, (113117/250000)⟩, ⟨57, true, (102349/1000000)⟩, ⟨147, true, (112367/1000000)⟩, ⟨149, true, (167599/1000000)⟩, ⟨139, true, (7127/31250)⟩, ⟨148, true, (158137/1000000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 29, 31, 33, 34, 35, 37, 38, 41, 45, 53, 54, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [67, 15, 53], ⟨128, true, (179027/500000)⟩⟩, ⟨.polynomial 69, [61, 10, 15], ⟨135, true, (553971/1000000)⟩⟩, ⟨.polynomial 70, [62, 10, 14], ⟨356, true, (449369/1000000)⟩⟩, ⟨.polynomial 53, [61, 34, 17], ⟨145, true, (329697/1000000)⟩⟩, ⟨.polynomial 71, [62, 23, 16], ⟨456, true, (158649/500000)⟩⟩, ⟨.polynomial 54, [19, 59, 12], ⟨158, true, (436063/1000000)⟩⟩, ⟨.polynomial 0, [87, 10, 82, 12, 55], ⟨25, true, (233781/1000000)⟩⟩, ⟨.polynomial 55, [34, 40, 9, 31, 49], ⟨239, true, (137087/500000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (137087/500000)⟩, ⟨25, true, (233781/1000000)⟩, ⟨158, true, (436063/1000000)⟩, ⟨456, true, (158649/500000)⟩, ⟨145, true, (329697/1000000)⟩, ⟨356, true, (449369/1000000)⟩, ⟨135, true, (553971/1000000)⟩, ⟨128, true, (179027/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [30, 42, 77, 69, 29], ⟨248, true, (10213/100000)⟩⟩, ⟨.polynomial 3, [72, 66, 70, 5, 29], ⟨148, true, (1281/8000)⟩⟩, ⟨.polynomial 78, [74, 42, 73, 33, 50], ⟨349, true, (65461/250000)⟩⟩, ⟨.polynomial 5, [36, 71, 79, 9, 58], ⟨157, true, (4987/40000)⟩⟩, ⟨.polynomial 79, [38, 67, 37, 35, 52], ⟨259, true, (283549/1000000)⟩⟩, ⟨.polynomial 8, [15, 68, 79, 11, 57], ⟨139, true, (229203/1000000)⟩⟩, ⟨.polynomial 9, [83, 69, 80, 10, 58], ⟨149, true, (168197/1000000)⟩⟩, ⟨.polynomial 10, [14, 70, 81, 9, 59], ⟨189, true, (188363/1000000)⟩⟩]
def state43 : List Endpoint := [⟨189, true, (188363/1000000)⟩, ⟨149, true, (168197/1000000)⟩, ⟨139, true, (229203/1000000)⟩, ⟨259, true, (283549/1000000)⟩, ⟨157, true, (4987/40000)⟩, ⟨349, true, (65461/250000)⟩, ⟨148, true, (1281/8000)⟩, ⟨248, true, (10213/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 80, [46, 72, 19, 74, 52], ⟨579, true, (11847/125000)⟩⟩, ⟨.polynomial 59, [15, 88, 76, 21, 14, 89, 66], ⟨156, true, (153907/1000000)⟩⟩, ⟨.polynomial 60, [24, 85, 15, 97, 92, 20, 62], ⟨36, true, (78281/500000)⟩⟩, ⟨.polynomial 73, [47, 86, 14, 98, 93, 88, 63], ⟨46, true, (135811/1000000)⟩⟩, ⟨.polynomial 61, [76, 26, 23, 84, 25, 80, 61], ⟨47, true, (95337/500000)⟩⟩, ⟨.polynomial 62, [90, 81, 52, 48, 21, 85, 63], ⟨247, true, (40633/250000)⟩⟩, ⟨.polynomial 16, [35, 86, 78, 20, 7, 82, 63], ⟨147, true, (112887/1000000)⟩⟩, ⟨.polynomial 63, [78, 39, 89, 20, 10, 82, 67], ⟨369, true, (40951/200000)⟩⟩]
def state44 : List Endpoint := [⟨369, true, (40951/200000)⟩, ⟨147, true, (112887/1000000)⟩, ⟨247, true, (40633/250000)⟩, ⟨47, true, (95337/500000)⟩, ⟨46, true, (135811/1000000)⟩, ⟨36, true, (78281/500000)⟩, ⟨156, true, (153907/1000000)⟩, ⟨579, true, (11847/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 19, [51, 1, 84, 93, 92, 87, 64], ⟨237, true, (48873/200000)⟩⟩, ⟨.polynomial 64, [106, 42, 17, 99, 101, 22, 74], ⟨256, true, (202847/1000000)⟩⟩, ⟨.polynomial 74, [107, 9, 55, 94, 102, 86, 72], ⟨57, true, (25707/250000)⟩⟩, ⟨.polynomial 25, [91, 40, 25, 83, 90, 10, 67], ⟨379, true, (99331/500000)⟩⟩, ⟨.polynomial 65, [38, 1, 88], ⟨35, true, (285227/500000)⟩⟩, ⟨.polynomial 26, [10, 100, 5], ⟨39, true, (454317/1000000)⟩⟩, ⟨.polynomial 75, [9, 3, 88], ⟨45, true, (193251/500000)⟩⟩, ⟨.polynomial 27, [11, 102, 49], ⟨49, true, (56193/125000)⟩⟩]
def state45 : List Endpoint := [⟨49, true, (56193/125000)⟩, ⟨45, true, (193251/500000)⟩, ⟨39, true, (454317/1000000)⟩, ⟨35, true, (285227/500000)⟩, ⟨379, true, (99331/500000)⟩, ⟨57, true, (25707/250000)⟩, ⟨256, true, (202847/1000000)⟩, ⟨237, true, (48873/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨49, true, (56193/125000)⟩, ⟨45, true, (193251/500000)⟩, ⟨39, true, (454317/1000000)⟩, ⟨35, true, (285227/500000)⟩, ⟨379, true, (99331/500000)⟩, ⟨57, true, (25707/250000)⟩, ⟨256, true, (202847/1000000)⟩, ⟨237, true, (48873/200000)⟩, ⟨369, true, (40951/200000)⟩, ⟨147, true, (112887/1000000)⟩, ⟨247, true, (40633/250000)⟩, ⟨47, true, (95337/500000)⟩, ⟨46, true, (135811/1000000)⟩, ⟨36, true, (78281/500000)⟩, ⟨156, true, (153907/1000000)⟩, ⟨579, true, (11847/125000)⟩, ⟨189, true, (188363/1000000)⟩, ⟨149, true, (168197/1000000)⟩, ⟨139, true, (229203/1000000)⟩, ⟨157, true, (4987/40000)⟩, ⟨349, true, (65461/250000)⟩, ⟨148, true, (1281/8000)⟩, ⟨248, true, (10213/100000)⟩, ⟨25, true, (233781/1000000)⟩, ⟨356, true, (449369/1000000)⟩, ⟨128, true, (179027/500000)⟩, ⟨258, true, (193567/500000)⟩, ⟨123, true, (36559/100000)⟩, ⟨79, true, (73867/200000)⟩, ⟨59, true, (11193/31250)⟩, ⟨178, true, (218733/1000000)⟩, ⟨137, true, (336641/1000000)⟩, ⟨27, true, (199443/1000000)⟩, ⟨179, true, (132957/1000000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (161604521861/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 29, 31, 33, 34, 35, 36, 39, 41, 43, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [7, 67, 59], ⟨235, true, (86073/200000)⟩⟩, ⟨.polynomial 31, [11, 68, 58], ⟨245, true, (87133/250000)⟩⟩, ⟨.polynomial 32, [8, 68, 16], ⟨125, true, (224877/500000)⟩⟩, ⟨.polynomial 76, [62, 34, 22], ⟨135, true, (138579/250000)⟩⟩, ⟨.polynomial 35, [63, 8, 19], ⟨359, true, (193219/500000)⟩⟩, ⟨.polynomial 36, [62, 14, 24], ⟨145, true, (165281/500000)⟩⟩, ⟨.polynomial 81, [63, 61, 21], ⟨459, true, (35097/125000)⟩⟩, ⟨.polynomial 37, [26, 60, 37], ⟨158, true, (54551/125000)⟩⟩]
def state46 : List Endpoint := [⟨158, true, (54551/125000)⟩, ⟨459, true, (35097/125000)⟩, ⟨145, true, (165281/500000)⟩, ⟨359, true, (193219/500000)⟩, ⟨135, true, (138579/250000)⟩, ⟨125, true, (224877/500000)⟩, ⟨245, true, (87133/250000)⟩, ⟨235, true, (86073/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [40, 42], ⟨267, true, (157799/1000000)⟩⟩, ⟨.polynomial 38, [8, 53], ⟨234, true, (140089/1000000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (334719/500000)⟩⟩, ⟨.polynomial 77, [7], ⟨345, false, (111421/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [62, 76, 82, 89, 23, 22, 67], ⟨467, true, (1957/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [62, 71, 85, 26, 13, 33, 30], ⟨469, true, (3461/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [63, 72, 86, 27, 43, 9, 68], ⟨569, true, (172409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 73, 87, 28, 43, 19, 48], ⟨679, true, (175899/1000000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (175899/1000000)⟩, ⟨569, true, (172409/1000000)⟩, ⟨469, true, (3461/15625)⟩, ⟨467, true, (1957/15625)⟩, ⟨345, false, (111421/250000)⟩, ⟨134, false, (334719/500000)⟩, ⟨234, true, (140089/1000000)⟩, ⟨267, true, (157799/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [63, 30, 88, 89, 96, 15, 43], ⟨236, true, (44927/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [64, 31, 89, 90, 93, 43, 42], ⟨268, true, (172491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [64, 77, 85, 25, 95, 31, 91], ⟨67, true, (10091/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [65, 78, 86, 26, 16, 15], ⟨157, true, (124959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 79, 87, 27, 85, 38, 74], ⟨179, true, (133099/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 72, 85, 87, 88, 1, 36], ⟨567, true, (49753/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [61, 2, 31, 79, 44, 48, 47], ⟨278, true, (202629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [61, 38, 78, 80, 102, 46, 98], ⟨27, true, (24953/125000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (24953/125000)⟩, ⟨278, true, (202629/1000000)⟩, ⟨567, true, (49753/500000)⟩, ⟨179, true, (133099/1000000)⟩, ⟨157, true, (124959/1000000)⟩, ⟨67, true, (10091/100000)⟩, ⟨268, true, (172491/1000000)⟩, ⟨236, true, (44927/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [62, 39, 79, 81, 98, 27, 26], ⟨37, true, (75081/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 40, 80, 82, 87, 21, 43], ⟨137, true, (338113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [64, 41, 81, 83, 87, 50, 34], ⟨367, true, (258353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [65, 42, 82, 84, 64, 41, 78], ⟨167, true, (113571/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [66, 43, 83, 85, 49, 20, 44], ⟨178, true, (221199/1000000)⟩⟩, ⟨.polynomial 43, [4, 34, 88], ⟨35, true, (571233/1000000)⟩⟩, ⟨.polynomial 44, [42, 100, 16], ⟨49, true, (90063/200000)⟩⟩, ⟨.polynomial 45, [104, 101, 16], ⟨59, true, (358409/1000000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (358409/1000000)⟩, ⟨49, true, (90063/200000)⟩, ⟨35, true, (571233/1000000)⟩, ⟨178, true, (221199/1000000)⟩, ⟨167, true, (113571/1000000)⟩, ⟨367, true, (258353/1000000)⟩, ⟨137, true, (338113/1000000)⟩, ⟨37, true, (75081/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [13, 102, 16], ⟨79, true, (369809/1000000)⟩⟩, ⟨.polynomial 48, [16, 99, 91], ⟨123, true, (91427/250000)⟩⟩, ⟨.polynomial 51, [101, 11, 87], ⟨258, true, (388629/1000000)⟩⟩, ⟨.polynomial 68, [101, 26, 7], ⟨127, true, (36437/100000)⟩⟩, ⟨.polynomial 52, [102, 18, 88], ⟨128, true, (358491/1000000)⟩⟩, ⟨.polynomial 69, [96, 11, 17], ⟨135, true, (69509/125000)⟩⟩, ⟨.polynomial 70, [97, 11, 16], ⟨356, true, (450859/1000000)⟩⟩, ⟨.polynomial 53, [96, 48, 19], ⟨145, true, (165423/500000)⟩⟩]
def state50 : List Endpoint := [⟨145, true, (165423/500000)⟩, ⟨356, true, (450859/1000000)⟩, ⟨135, true, (69509/125000)⟩, ⟨128, true, (358491/1000000)⟩, ⟨127, true, (36437/100000)⟩, ⟨258, true, (388629/1000000)⟩, ⟨123, true, (91427/250000)⟩, ⟨79, true, (369809/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨145, true, (165423/500000)⟩, ⟨356, true, (450859/1000000)⟩, ⟨135, true, (69509/125000)⟩, ⟨128, true, (358491/1000000)⟩, ⟨127, true, (36437/100000)⟩, ⟨258, true, (388629/1000000)⟩, ⟨123, true, (91427/250000)⟩, ⟨79, true, (369809/1000000)⟩, ⟨59, true, (358409/1000000)⟩, ⟨49, true, (90063/200000)⟩, ⟨35, true, (571233/1000000)⟩, ⟨178, true, (221199/1000000)⟩, ⟨137, true, (338113/1000000)⟩, ⟨37, true, (75081/200000)⟩, ⟨27, true, (24953/125000)⟩, ⟨567, true, (49753/500000)⟩, ⟨179, true, (133099/1000000)⟩, ⟨157, true, (124959/1000000)⟩, ⟨236, true, (44927/250000)⟩, ⟨569, true, (172409/1000000)⟩, ⟨469, true, (3461/15625)⟩, ⟨467, true, (1957/15625)⟩, ⟨345, false, (111421/250000)⟩, ⟨134, false, (334719/500000)⟩, ⟨234, true, (140089/1000000)⟩, ⟨459, true, (35097/125000)⟩, ⟨359, true, (193219/500000)⟩, ⟨125, true, (224877/500000)⟩, ⟨245, true, (87133/250000)⟩, ⟨235, true, (86073/200000)⟩, ⟨45, true, (193251/500000)⟩, ⟨39, true, (454317/1000000)⟩, ⟨57, true, (25707/250000)⟩, ⟨147, true, (112887/1000000)⟩, ⟨149, true, (168197/1000000)⟩, ⟨139, true, (229203/1000000)⟩, ⟨148, true, (1281/8000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 23, 25, 26, 27, 28, 29, 30, 33, 35, 37, 38, 39, 41, 42, 45, 49, 57, 58, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [60, 21, 15], ⟨456, true, (158877/500000)⟩⟩, ⟨.polynomial 54, [18, 57, 12], ⟨158, true, (219579/500000)⟩⟩, ⟨.polynomial 55, [31, 37, 8, 28, 46], ⟨239, true, (17217/62500)⟩⟩, ⟨.polynomial 56, [27, 39, 74, 66, 26], ⟨248, true, (102797/1000000)⟩⟩, ⟨.polynomial 3, [69, 63, 67, 4, 26], ⟨148, true, (32297/200000)⟩⟩, ⟨.polynomial 78, [71, 39, 70, 30, 47], ⟨349, true, (4098/15625)⟩⟩, ⟨.polynomial 5, [33, 68, 76, 8, 55], ⟨157, true, (62589/500000)⟩⟩, ⟨.polynomial 79, [35, 64, 34, 32, 49], ⟨259, true, (284927/1000000)⟩⟩]
def state51 : List Endpoint := [⟨259, true, (284927/1000000)⟩, ⟨157, true, (62589/500000)⟩, ⟨349, true, (4098/15625)⟩, ⟨148, true, (32297/200000)⟩, ⟨248, true, (102797/1000000)⟩, ⟨239, true, (17217/62500)⟩, ⟨158, true, (219579/500000)⟩, ⟨456, true, (158877/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 8, [14, 65, 76, 10, 54], ⟨139, true, (28741/125000)⟩⟩, ⟨.polynomial 9, [80, 66, 77, 9, 55], ⟨149, true, (168587/1000000)⟩⟩, ⟨.polynomial 10, [13, 67, 78, 8, 56], ⟨189, true, (94731/500000)⟩⟩, ⟨.polynomial 80, [43, 69, 18, 71, 49], ⟨579, true, (11871/125000)⟩⟩, ⟨.polynomial 59, [14, 85, 73, 20, 13, 86, 63], ⟨156, true, (154339/1000000)⟩⟩, ⟨.polynomial 60, [23, 82, 14, 94, 89, 19, 59], ⟨36, true, (78443/500000)⟩⟩, ⟨.polynomial 73, [44, 83, 13, 95, 90, 85, 60], ⟨46, true, (135997/1000000)⟩⟩, ⟨.polynomial 61, [73, 25, 22, 81, 24, 77, 58], ⟨47, true, (38211/200000)⟩⟩]
def state52 : List Endpoint := [⟨47, true, (38211/200000)⟩, ⟨46, true, (135997/1000000)⟩, ⟨36, true, (78443/500000)⟩, ⟨156, true, (154339/1000000)⟩, ⟨579, true, (11871/125000)⟩, ⟨189, true, (94731/500000)⟩, ⟨149, true, (168587/1000000)⟩, ⟨139, true, (28741/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 62, [87, 78, 49, 45, 20, 82, 60], ⟨247, true, (162937/1000000)⟩⟩, ⟨.polynomial 16, [33, 83, 75, 19, 7, 79, 60], ⟨147, true, (56611/500000)⟩⟩, ⟨.polynomial 63, [75, 36, 86, 19, 10, 79, 64], ⟨369, true, (20543/100000)⟩⟩, ⟨.polynomial 19, [48, 1, 81, 90, 89, 84, 61], ⟨237, true, (244747/1000000)⟩⟩, ⟨.polynomial 64, [102, 39, 17, 96, 98, 21, 71], ⟨256, true, (101763/500000)⟩⟩, ⟨.polynomial 74, [103, 9, 52, 91, 99, 83, 69], ⟨57, true, (51541/500000)⟩⟩, ⟨.polynomial 25, [88, 38, 24, 80, 87, 10, 64], ⟨379, true, (99599/500000)⟩⟩, ⟨.polynomial 65, [36, 1, 85], ⟨35, true, (571487/1000000)⟩⟩]
def state53 : List Endpoint := [⟨35, true, (571487/1000000)⟩, ⟨379, true, (99599/500000)⟩, ⟨57, true, (51541/500000)⟩, ⟨256, true, (101763/500000)⟩, ⟨237, true, (244747/1000000)⟩, ⟨369, true, (20543/100000)⟩, ⟨147, true, (56611/500000)⟩, ⟨247, true, (162937/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 26, [10, 97, 5], ⟨39, true, (113829/250000)⟩⟩, ⟨.polynomial 75, [9, 3, 85], ⟨45, true, (387137/1000000)⟩⟩, ⟨.polynomial 27, [11, 99, 46], ⟨49, true, (450501/1000000)⟩⟩, ⟨.polynomial 29, [7, 97, 89], ⟨235, true, (430747/1000000)⟩⟩, ⟨.polynomial 31, [11, 98, 88], ⟨245, true, (348937/1000000)⟩⟩, ⟨.polynomial 32, [8, 98, 16], ⟨125, true, (90173/200000)⟩⟩, ⟨.polynomial 76, [92, 42, 23], ⟨135, true, (556291/1000000)⟩⟩, ⟨.polynomial 35, [93, 8, 19], ⟨359, true, (193583/500000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (193583/500000)⟩, ⟨135, true, (556291/1000000)⟩, ⟨125, true, (90173/200000)⟩, ⟨245, true, (348937/1000000)⟩, ⟨235, true, (430747/1000000)⟩, ⟨49, true, (450501/1000000)⟩, ⟨45, true, (387137/1000000)⟩, ⟨39, true, (113829/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨359, true, (193583/500000)⟩, ⟨135, true, (556291/1000000)⟩, ⟨125, true, (90173/200000)⟩, ⟨245, true, (348937/1000000)⟩, ⟨235, true, (430747/1000000)⟩, ⟨49, true, (450501/1000000)⟩, ⟨45, true, (387137/1000000)⟩, ⟨39, true, (113829/250000)⟩, ⟨35, true, (571487/1000000)⟩, ⟨379, true, (99599/500000)⟩, ⟨57, true, (51541/500000)⟩, ⟨237, true, (244747/1000000)⟩, ⟨369, true, (20543/100000)⟩, ⟨147, true, (56611/500000)⟩, ⟨247, true, (162937/1000000)⟩, ⟨47, true, (38211/200000)⟩, ⟨46, true, (135997/1000000)⟩, ⟨36, true, (78443/500000)⟩, ⟨156, true, (154339/1000000)⟩, ⟨579, true, (11871/125000)⟩, ⟨189, true, (94731/500000)⟩, ⟨149, true, (168587/1000000)⟩, ⟨139, true, (28741/125000)⟩, ⟨157, true, (62589/500000)⟩, ⟨349, true, (4098/15625)⟩, ⟨148, true, (32297/200000)⟩, ⟨248, true, (102797/1000000)⟩, ⟨356, true, (450859/1000000)⟩, ⟨128, true, (358491/1000000)⟩, ⟨258, true, (388629/1000000)⟩, ⟨123, true, (91427/250000)⟩, ⟨79, true, (369809/1000000)⟩, ⟨59, true, (358409/1000000)⟩, ⟨178, true, (221199/1000000)⟩, ⟨27, true, (24953/125000)⟩, ⟨179, true, (133099/1000000)⟩, ⟨26, false, (213603/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (33471/250000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 33, 35, 37, 38, 39, 40, 43, 46, 48, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 81, [59, 57, 19], ⟨459, true, (35121/125000)⟩⟩, ⟨.polynomial 37, [24, 56, 34], ⟨158, true, (439377/1000000)⟩⟩, ⟨.polynomial 66, [36, 38], ⟨267, true, (78971/500000)⟩⟩, ⟨.polynomial 77, [4], ⟨345, false, (443709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [56, 70, 76, 83, 19, 18, 61], ⟨467, true, (125399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 65, 79, 22, 10, 29, 26], ⟨469, true, (11099/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 66, 80, 23, 38, 6, 62], ⟨569, true, (86273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 67, 81, 24, 38, 16, 42], ⟨679, true, (11009/62500)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (11009/62500)⟩, ⟨569, true, (86273/500000)⟩, ⟨469, true, (11099/50000)⟩, ⟨467, true, (125399/1000000)⟩, ⟨345, false, (443709/1000000)⟩, ⟨267, true, (78971/500000)⟩, ⟨158, true, (439377/1000000)⟩, ⟨459, true, (35121/125000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [57, 26, 82, 83, 89, 12, 38], ⟨236, true, (179779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [58, 27, 83, 84, 87, 38, 37], ⟨268, true, (34553/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [58, 71, 79, 21, 89, 27, 85], ⟨67, true, (2019/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [59, 72, 80, 22, 13, 12], ⟨157, true, (125343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [60, 73, 81, 23, 79, 34, 68], ⟨179, true, (133189/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 66, 79, 81, 82, 1, 32], ⟨567, true, (99617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [55, 2, 27, 73, 40, 43, 42], ⟨278, true, (203597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [55, 34, 72, 74, 91, 23, 22], ⟨37, true, (93953/250000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (93953/250000)⟩, ⟨278, true, (203597/1000000)⟩, ⟨567, true, (99617/1000000)⟩, ⟨179, true, (133189/1000000)⟩, ⟨157, true, (125343/1000000)⟩, ⟨67, true, (2019/20000)⟩, ⟨268, true, (34553/200000)⟩, ⟨236, true, (179779/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [56, 35, 73, 75, 80, 17, 38], ⟨137, true, (84757/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [57, 36, 74, 76, 80, 44, 29], ⟨367, true, (259063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [58, 37, 75, 77, 57, 36, 71], ⟨167, true, (4547/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [59, 38, 76, 78, 44, 17, 39], ⟨178, true, (222829/1000000)⟩⟩, ⟨.polynomial 43, [4, 30, 81], ⟨35, true, (285947/500000)⟩⟩, ⟨.polynomial 44, [37, 93, 15], ⟨49, true, (450977/1000000)⟩⟩, ⟨.polynomial 45, [97, 94, 15], ⟨59, true, (179273/500000)⟩⟩, ⟨.polynomial 46, [12, 95, 15], ⟨79, true, (185047/500000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (185047/500000)⟩, ⟨59, true, (179273/500000)⟩, ⟨49, true, (450977/1000000)⟩, ⟨35, true, (285947/500000)⟩, ⟨178, true, (222829/1000000)⟩, ⟨167, true, (4547/40000)⟩, ⟨367, true, (259063/1000000)⟩, ⟨137, true, (84757/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [15, 92, 84], ⟨123, true, (365779/1000000)⟩⟩, ⟨.polynomial 51, [94, 10, 80], ⟨258, true, (389597/1000000)⟩⟩, ⟨.polynomial 68, [94, 23, 7], ⟨127, true, (364617/1000000)⟩⟩, ⟨.polynomial 52, [95, 17, 81], ⟨128, true, (71753/200000)⟩⟩, ⟨.polynomial 69, [89, 11, 16], ⟨135, true, (557371/1000000)⟩⟩, ⟨.polynomial 70, [90, 11, 15], ⟨356, true, (2823/6250)⟩⟩, ⟨.polynomial 53, [89, 43, 18], ⟨145, true, (66313/200000)⟩⟩, ⟨.polynomial 71, [90, 26, 17], ⟨456, true, (4969/15625)⟩⟩]
def state58 : List Endpoint := [⟨456, true, (4969/15625)⟩, ⟨145, true, (66313/200000)⟩, ⟨356, true, (2823/6250)⟩, ⟨135, true, (557371/1000000)⟩, ⟨128, true, (71753/200000)⟩, ⟨127, true, (364617/1000000)⟩, ⟨258, true, (389597/1000000)⟩, ⟨123, true, (365779/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨456, true, (4969/15625)⟩, ⟨145, true, (66313/200000)⟩, ⟨356, true, (2823/6250)⟩, ⟨135, true, (557371/1000000)⟩, ⟨128, true, (71753/200000)⟩, ⟨127, true, (364617/1000000)⟩, ⟨258, true, (389597/1000000)⟩, ⟨123, true, (365779/1000000)⟩, ⟨79, true, (185047/500000)⟩, ⟨59, true, (179273/500000)⟩, ⟨49, true, (450977/1000000)⟩, ⟨35, true, (285947/500000)⟩, ⟨178, true, (222829/1000000)⟩, ⟨137, true, (84757/250000)⟩, ⟨37, true, (93953/250000)⟩, ⟨179, true, (133189/1000000)⟩, ⟨157, true, (125343/1000000)⟩, ⟨236, true, (179779/1000000)⟩, ⟨569, true, (86273/500000)⟩, ⟨469, true, (11099/50000)⟩, ⟨345, false, (443709/1000000)⟩, ⟨459, true, (35121/125000)⟩, ⟨359, true, (193583/500000)⟩, ⟨125, true, (90173/200000)⟩, ⟨245, true, (348937/1000000)⟩, ⟨235, true, (430747/1000000)⟩, ⟨45, true, (387137/1000000)⟩, ⟨39, true, (113829/250000)⟩, ⟨57, true, (51541/500000)⟩, ⟨147, true, (56611/500000)⟩, ⟨149, true, (168587/1000000)⟩, ⟨139, true, (28741/125000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨15, false, (6542161353/10000000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨29, false, (6027554679/12500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 23, 25, 26, 28, 31, 32, 34, 35, 36, 38, 39, 42, 45, 53, 54, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 54, [16, 49, 12], ⟨158, true, (110293/250000)⟩⟩, ⟨.polynomial 55, [26, 32, 8, 23, 38], ⟨239, true, (276269/1000000)⟩⟩, ⟨.polynomial 3, [60, 54, 58, 3, 22], ⟨148, true, (81177/500000)⟩⟩, ⟨.polynomial 78, [62, 33, 61, 24, 38], ⟨349, true, (52503/200000)⟩⟩, ⟨.polynomial 5, [27, 59, 67, 7, 46], ⟨157, true, (62739/500000)⟩⟩, ⟨.polynomial 79, [29, 55, 28, 26, 40], ⟨259, true, (285711/1000000)⟩⟩, ⟨.polynomial 8, [13, 56, 67, 9, 45], ⟨139, true, (230377/1000000)⟩⟩, ⟨.polynomial 9, [71, 57, 68, 8, 46], ⟨149, true, (168831/1000000)⟩⟩]
def state59 : List Endpoint := [⟨149, true, (168831/1000000)⟩, ⟨139, true, (230377/1000000)⟩, ⟨259, true, (285711/1000000)⟩, ⟨157, true, (62739/500000)⟩, ⟨349, true, (52503/200000)⟩, ⟨148, true, (81177/500000)⟩, ⟨239, true, (276269/1000000)⟩, ⟨158, true, (110293/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 10, [12, 58, 69, 7, 47], ⟨189, true, (5943/31250)⟩⟩, ⟨.polynomial 80, [37, 60, 17, 62, 41], ⟨579, true, (23769/250000)⟩⟩, ⟨.polynomial 59, [13, 76, 64, 19, 12, 77, 54], ⟨156, true, (30919/200000)⟩⟩, ⟨.polynomial 60, [22, 73, 13, 85, 80, 18, 50], ⟨36, true, (78531/500000)⟩⟩, ⟨.polynomial 73, [38, 74, 12, 86, 81, 76, 51], ⟨46, true, (136099/1000000)⟩⟩, ⟨.polynomial 61, [64, 24, 21, 72, 23, 68, 49], ⟨47, true, (191269/1000000)⟩⟩, ⟨.polynomial 62, [78, 69, 43, 39, 19, 73, 51], ⟨247, true, (163189/1000000)⟩⟩, ⟨.polynomial 16, [30, 74, 66, 18, 7, 70, 51], ⟨147, true, (113429/1000000)⟩⟩]
def state60 : List Endpoint := [⟨147, true, (113429/1000000)⟩, ⟨247, true, (163189/1000000)⟩, ⟨47, true, (191269/1000000)⟩, ⟨46, true, (136099/1000000)⟩, ⟨36, true, (78531/500000)⟩, ⟨156, true, (30919/200000)⟩, ⟨579, true, (23769/250000)⟩, ⟨189, true, (5943/31250)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [66, 33, 77, 18, 10, 70, 55], ⟨369, true, (41161/200000)⟩⟩, ⟨.polynomial 19, [42, 1, 72, 81, 80, 75, 52], ⟨237, true, (30623/125000)⟩⟩, ⟨.polynomial 64, [93, 36, 16, 87, 89, 20, 62], ⟨256, true, (20391/100000)⟩⟩, ⟨.polynomial 74, [94, 9, 46, 82, 90, 74, 60], ⟨57, true, (5161/50000)⟩⟩, ⟨.polynomial 25, [79, 35, 23, 71, 78, 10, 55], ⟨379, true, (99761/500000)⟩⟩, ⟨.polynomial 65, [35, 1, 76], ⟨35, true, (8938/15625)⟩⟩, ⟨.polynomial 26, [10, 88, 5], ⟨39, true, (455867/1000000)⟩⟩, ⟨.polynomial 75, [9, 3, 76], ⟨45, true, (387489/1000000)⟩⟩]
def state61 : List Endpoint := [⟨45, true, (387489/1000000)⟩, ⟨39, true, (455867/1000000)⟩, ⟨35, true, (8938/15625)⟩, ⟨379, true, (99761/500000)⟩, ⟨57, true, (5161/50000)⟩, ⟨256, true, (20391/100000)⟩, ⟨237, true, (30623/125000)⟩, ⟨369, true, (41161/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 27, [11, 90, 43], ⟨49, true, (451079/1000000)⟩⟩, ⟨.polynomial 29, [7, 88, 80], ⟨235, true, (53873/125000)⟩⟩, ⟨.polynomial 32, [7, 88, 15], ⟨125, true, (90301/200000)⟩⟩, ⟨.polynomial 76, [82, 40, 22], ⟨135, true, (278753/500000)⟩⟩, ⟨.polynomial 35, [83, 7, 18], ⟨359, true, (193799/500000)⟩⟩, ⟨.polynomial 81, [82, 80, 19], ⟨459, true, (70269/250000)⟩⟩, ⟨.polynomial 37, [25, 79, 42], ⟨158, true, (441307/1000000)⟩⟩, ⟨.polynomial 77, [3], ⟨345, false, (221247/500000)⟩⟩]
def state62 : List Endpoint := [⟨345, false, (221247/500000)⟩, ⟨158, true, (441307/1000000)⟩, ⟨459, true, (70269/250000)⟩, ⟨359, true, (193799/500000)⟩, ⟨135, true, (278753/500000)⟩, ⟨125, true, (90301/200000)⟩, ⟨235, true, (53873/125000)⟩, ⟨49, true, (451079/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,7, false⟩, [78, 92, 98, 105, 18, 17, 83], ⟨467, true, (125489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [78, 87, 101, 21, 8, 29, 25], ⟨469, true, (222271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [79, 88, 102, 22, 43, 5, 84], ⟨569, true, (172627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 89, 103, 23, 43, 14, 50], ⟨679, true, (35259/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [79, 25, 104, 105, 111, 10, 43], ⟨236, true, (89911/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [80, 26, 105, 106, 109, 43, 41], ⟨268, true, (86471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [80, 93, 101, 20, 111, 26, 107], ⟨67, true, (25243/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [81, 94, 102, 21, 12, 11], ⟨157, true, (62787/500000)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (62787/500000)⟩, ⟨67, true, (25243/250000)⟩, ⟨268, true, (86471/500000)⟩, ⟨236, true, (89911/500000)⟩, ⟨679, true, (35259/200000)⟩, ⟨569, true, (172627/1000000)⟩, ⟨469, true, (222271/1000000)⟩, ⟨467, true, (125489/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨157, true, (62787/500000)⟩, ⟨67, true, (25243/250000)⟩, ⟨268, true, (86471/500000)⟩, ⟨236, true, (89911/500000)⟩, ⟨679, true, (35259/200000)⟩, ⟨569, true, (172627/1000000)⟩, ⟨469, true, (222271/1000000)⟩, ⟨467, true, (125489/1000000)⟩, ⟨345, false, (221247/500000)⟩, ⟨158, true, (441307/1000000)⟩, ⟨459, true, (70269/250000)⟩, ⟨359, true, (193799/500000)⟩, ⟨135, true, (278753/500000)⟩, ⟨125, true, (90301/200000)⟩, ⟨235, true, (53873/125000)⟩, ⟨45, true, (387489/1000000)⟩, ⟨39, true, (455867/1000000)⟩, ⟨35, true, (8938/15625)⟩, ⟨57, true, (5161/50000)⟩, ⟨237, true, (30623/125000)⟩, ⟨369, true, (41161/200000)⟩, ⟨147, true, (113429/1000000)⟩, ⟨46, true, (136099/1000000)⟩, ⟨579, true, (23769/250000)⟩, ⟨189, true, (5943/31250)⟩, ⟨149, true, (168831/1000000)⟩, ⟨139, true, (230377/1000000)⟩, ⟨148, true, (81177/500000)⟩, ⟨356, true, (2823/6250)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨39, false, (822707290607/1000000000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (11348230547/50000000000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 27, 30, 31, 32, 33, 37, 42, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [39, 50, 58, 19, 56, 26, 45], ⟨179, true, (26649/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 43, 56, 58, 59, 1, 24], ⟨567, true, (49841/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [33, 25, 48, 50, 67, 19, 18], ⟨37, true, (11751/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [34, 26, 49, 51, 56, 15, 29], ⟨137, true, (339589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [35, 27, 50, 52, 56, 32, 24], ⟨367, true, (51891/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [36, 28, 51, 53, 32, 14, 29], ⟨178, true, (5597/25000)⟩⟩, ⟨.polynomial 43, [3, 24, 56], ⟨35, true, (143063/250000)⟩⟩, ⟨.polynomial 44, [29, 68, 13], ⟨49, true, (45137/100000)⟩⟩]
def state64 : List Endpoint := [⟨49, true, (45137/100000)⟩, ⟨35, true, (143063/250000)⟩, ⟨178, true, (5597/25000)⟩, ⟨367, true, (51891/200000)⟩, ⟨137, true, (339589/1000000)⟩, ⟨37, true, (11751/31250)⟩, ⟨567, true, (49841/500000)⟩, ⟨179, true, (26649/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [72, 69, 13], ⟨59, true, (358627/1000000)⟩⟩, ⟨.polynomial 46, [10, 70, 13], ⟨79, true, (370267/1000000)⟩⟩, ⟨.polynomial 48, [13, 67, 59], ⟨123, true, (182911/500000)⟩⟩, ⟨.polynomial 52, [68, 13, 54], ⟨128, true, (179471/500000)⟩⟩, ⟨.polynomial 69, [62, 8, 12], ⟨135, true, (558163/1000000)⟩⟩, ⟨.polynomial 70, [63, 8, 11], ⟨356, true, (452137/1000000)⟩⟩, ⟨.polynomial 53, [62, 35, 14], ⟨145, true, (332003/1000000)⟩⟩, ⟨.polynomial 71, [63, 22, 13], ⟨456, true, (318171/1000000)⟩⟩]
def state65 : List Endpoint := [⟨456, true, (318171/1000000)⟩, ⟨145, true, (332003/1000000)⟩, ⟨356, true, (452137/1000000)⟩, ⟨135, true, (558163/1000000)⟩, ⟨128, true, (179471/500000)⟩, ⟨123, true, (182911/500000)⟩, ⟨79, true, (370267/1000000)⟩, ⟨59, true, (358627/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [16, 60, 10], ⟨158, true, (221227/500000)⟩⟩, ⟨.polynomial 55, [31, 43, 6, 28, 51], ⟨239, true, (138377/500000)⟩⟩, ⟨.polynomial 3, [71, 65, 69, 3, 26], ⟨148, true, (40723/250000)⟩⟩, ⟨.polynomial 78, [73, 44, 72, 29, 51], ⟨349, true, (262657/1000000)⟩⟩, ⟨.polynomial 5, [33, 70, 78, 7, 59], ⟨157, true, (15707/125000)⟩⟩, ⟨.polynomial 8, [10, 66, 77, 8, 57], ⟨139, true, (230651/1000000)⟩⟩, ⟨.polynomial 9, [81, 67, 78, 7, 58], ⟨149, true, (168979/1000000)⟩⟩, ⟨.polynomial 10, [11, 68, 79, 6, 59], ⟨189, true, (190631/1000000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (190631/1000000)⟩, ⟨149, true, (168979/1000000)⟩, ⟨139, true, (230651/1000000)⟩, ⟨157, true, (15707/125000)⟩, ⟨349, true, (262657/1000000)⟩, ⟨148, true, (40723/250000)⟩, ⟨239, true, (138377/500000)⟩, ⟨158, true, (221227/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [42, 70, 14, 72, 53], ⟨579, true, (95139/1000000)⟩⟩, ⟨.polynomial 59, [12, 86, 74, 16, 11, 87, 65], ⟨156, true, (30949/200000)⟩⟩, ⟨.polynomial 60, [19, 83, 12, 94, 90, 15, 62], ⟨36, true, (157159/1000000)⟩⟩, ⟨.polynomial 73, [42, 84, 11, 95, 91, 86, 63], ⟨46, true, (34039/250000)⟩⟩, ⟨.polynomial 61, [74, 21, 18, 82, 20, 78, 61], ⟨47, true, (5981/31250)⟩⟩, ⟨.polynomial 16, [28, 83, 75, 16, 6, 79, 62], ⟨147, true, (28389/250000)⟩⟩, ⟨.polynomial 19, [44, 0, 80, 89, 88, 83, 62], ⟨237, true, (245131/1000000)⟩⟩, ⟨.polynomial 64, [100, 36, 13, 95, 97, 17, 71], ⟨256, true, (204129/1000000)⟩⟩]
def state67 : List Endpoint := [⟨256, true, (204129/1000000)⟩, ⟨237, true, (245131/1000000)⟩, ⟨147, true, (28389/250000)⟩, ⟨47, true, (5981/31250)⟩, ⟨46, true, (34039/250000)⟩, ⟨36, true, (157159/1000000)⟩, ⟨156, true, (30949/200000)⟩, ⟨579, true, (95139/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨256, true, (204129/1000000)⟩, ⟨237, true, (245131/1000000)⟩, ⟨147, true, (28389/250000)⟩, ⟨47, true, (5981/31250)⟩, ⟨46, true, (34039/250000)⟩, ⟨36, true, (157159/1000000)⟩, ⟨156, true, (30949/200000)⟩, ⟨579, true, (95139/1000000)⟩, ⟨189, true, (190631/1000000)⟩, ⟨149, true, (168979/1000000)⟩, ⟨139, true, (230651/1000000)⟩, ⟨157, true, (15707/125000)⟩, ⟨349, true, (262657/1000000)⟩, ⟨148, true, (40723/250000)⟩, ⟨135, true, (558163/1000000)⟩, ⟨79, true, (370267/1000000)⟩, ⟨59, true, (358627/1000000)⟩, ⟨178, true, (5597/25000)⟩, ⟨137, true, (339589/1000000)⟩, ⟨179, true, (26649/200000)⟩, ⟨469, true, (222271/1000000)⟩, ⟨39, true, (455867/1000000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (46370387517/100000000000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨135, false, (8711/10000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747269/1000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨13, false, (6542161353/10000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 22, 23, 26, 28, 31, 38, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 74, [57, 7, 21, 48, 55, 41, 31], ⟨57, true, (1614/15625)⟩⟩, ⟨.polynomial 25, [45, 20, 15, 38, 44, 8, 26], ⟨379, true, (199717/1000000)⟩⟩, ⟨.polynomial 75, [5, 1, 41], ⟨45, true, (48461/125000)⟩⟩, ⟨.polynomial 27, [7, 54, 23], ⟨49, true, (451427/1000000)⟩⟩, ⟨.polynomial 29, [5, 52, 45], ⟨235, true, (431131/1000000)⟩⟩, ⟨.polynomial 32, [5, 52, 11], ⟨125, true, (225937/500000)⟩⟩, ⟨.polynomial 76, [47, 24, 17], ⟨135, true, (111649/200000)⟩⟩, ⟨.polynomial 35, [48, 5, 14], ⟨359, true, (24241/62500)⟩⟩]
def state68 : List Endpoint := [⟨359, true, (24241/62500)⟩, ⟨135, true, (111649/200000)⟩, ⟨125, true, (225937/500000)⟩, ⟨235, true, (431131/1000000)⟩, ⟨49, true, (451427/1000000)⟩, ⟨45, true, (48461/125000)⟩, ⟨379, true, (199717/1000000)⟩, ⟨57, true, (1614/15625)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [47, 10, 19], ⟨145, true, (83053/250000)⟩⟩, ⟨.polynomial 37, [20, 44, 26], ⟨158, true, (55317/125000)⟩⟩, ⟨.polynomial 38, [5, 40], ⟨234, true, (70169/500000)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (166947/250000)⟩⟩, ⟨.polynomial 77, [5], ⟨345, false, (88351/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [46, 53, 65, 18, 9, 25, 22], ⟨469, true, (222447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 54, 66, 19, 30, 6, 50], ⟨569, true, (6907/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 55, 67, 20, 30, 13, 34], ⟨679, true, (44097/250000)⟩⟩]
def state69 : List Endpoint := [⟨679, true, (44097/250000)⟩, ⟨569, true, (6907/40000)⟩, ⟨469, true, (222447/1000000)⟩, ⟨345, false, (88351/200000)⟩, ⟨134, false, (166947/250000)⟩, ⟨234, true, (70169/500000)⟩, ⟨158, true, (55317/125000)⟩, ⟨145, true, (83053/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 57, 64, 17, 72, 21, 69], ⟨67, true, (12623/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [49, 58, 65, 18, 11, 10], ⟨157, true, (7857/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [50, 59, 66, 19, 64, 28, 54], ⟨179, true, (133279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 1, 37, 60, 61, 57, 32], ⟨478, true, (100461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [44, 27, 57, 59, 63, 13, 30], ⟨137, true, (339929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [45, 28, 58, 60, 34, 11, 29], ⟨178, true, (11227/50000)⟩⟩, ⟨.polynomial 44, [26, 73, 8], ⟨49, true, (451603/1000000)⟩⟩, ⟨.polynomial 45, [76, 74, 8], ⟨59, true, (14347/40000)⟩⟩]
def state70 : List Endpoint := [⟨59, true, (14347/40000)⟩, ⟨49, true, (451603/1000000)⟩, ⟨178, true, (11227/50000)⟩, ⟨137, true, (339929/1000000)⟩, ⟨478, true, (100461/1000000)⟩, ⟨179, true, (133279/1000000)⟩, ⟨157, true, (7857/62500)⟩, ⟨67, true, (12623/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨59, true, (14347/40000)⟩, ⟨49, true, (451603/1000000)⟩, ⟨178, true, (11227/50000)⟩, ⟨137, true, (339929/1000000)⟩, ⟨478, true, (100461/1000000)⟩, ⟨179, true, (133279/1000000)⟩, ⟨157, true, (7857/62500)⟩, ⟨67, true, (12623/125000)⟩, ⟨679, true, (44097/250000)⟩, ⟨345, false, (88351/200000)⟩, ⟨134, false, (166947/250000)⟩, ⟨234, true, (70169/500000)⟩, ⟨125, true, (225937/500000)⟩, ⟨235, true, (431131/1000000)⟩, ⟨45, true, (48461/125000)⟩, ⟨57, true, (1614/15625)⟩, ⟨147, true, (28389/250000)⟩, ⟨148, true, (40723/250000)⟩, ⟨47, false, (462841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (2784802173/5000000000)⟩, ⟨359, false, (746759/1000000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨125, false, (411333399093/500000000000)⟩, ⟨235, false, (747269/1000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2215197827/5000000000)⟩, ⟨345, true, (1289/10000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (249381960329/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (567316991/2000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 18, 19, 21, 23, 26, 37, 46, 47, 49, 50, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 46, [7, 42, 8], ⟨79, true, (92593/250000)⟩⟩, ⟨.polynomial 69, [33, 4, 7], ⟨135, true, (558641/1000000)⟩⟩, ⟨.polynomial 53, [32, 18, 8], ⟨145, true, (83067/250000)⟩⟩, ⟨.polynomial 82, [48, 32, 17, 36, 12], ⟨48, true, (70667/500000)⟩⟩, ⟨.polynomial 83, [0, 32, 5, 8, 22], ⟨489, true, (6321/50000)⟩⟩, ⟨.polynomial 56, [16, 22, 45, 38, 15], ⟨248, true, (103693/1000000)⟩⟩, ⟨.polynomial 3, [40, 35, 39, 3, 15], ⟨148, true, (8161/50000)⟩⟩, ⟨.polynomial 5, [19, 39, 46, 5, 31], ⟨157, true, (125761/1000000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (125761/1000000)⟩, ⟨148, true, (8161/50000)⟩, ⟨248, true, (103693/1000000)⟩, ⟨489, true, (6321/50000)⟩, ⟨48, true, (70667/500000)⟩, ⟨145, true, (83067/250000)⟩, ⟨135, true, (558641/1000000)⟩, ⟨79, true, (92593/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 9, [48, 35, 45, 5, 31], ⟨149, true, (169069/1000000)⟩⟩, ⟨.polynomial 80, [24, 37, 8, 39, 27], ⟨579, true, (3807/40000)⟩⟩, ⟨.polynomial 16, [15, 45, 38, 8, 1, 42, 31], ⟨147, true, (113633/1000000)⟩⟩, ⟨.polynomial 19, [24, 0, 43, 51, 50, 45, 31], ⟨237, true, (245221/1000000)⟩⟩, ⟨.polynomial 29, [0, 51, 44], ⟨235, true, (431221/1000000)⟩⟩, ⟨.polynomial 36, [43, 2, 5], ⟨145, true, (166197/500000)⟩⟩, ⟨.polynomial 81, [44, 42, 4], ⟨459, true, (11247/40000)⟩⟩, ⟨.polynomial 37, [7, 41, 17], ⟨158, true, (443301/1000000)⟩⟩]
def state72 : List Endpoint := [⟨158, true, (443301/1000000)⟩, ⟨459, true, (11247/40000)⟩, ⟨145, true, (166197/500000)⟩, ⟨235, true, (431221/1000000)⟩, ⟨237, true, (245221/1000000)⟩, ⟨147, true, (113633/1000000)⟩, ⟨579, true, (3807/40000)⟩, ⟨149, true, (169069/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨158, true, (443301/1000000)⟩, ⟨459, true, (11247/40000)⟩, ⟨145, true, (166197/500000)⟩, ⟨235, true, (431221/1000000)⟩, ⟨147, true, (113633/1000000)⟩, ⟨579, true, (3807/40000)⟩, ⟨148, true, (8161/50000)⟩, ⟨248, true, (103693/1000000)⟩, ⟨489, true, (6321/50000)⟩, ⟨79, true, (92593/250000)⟩, ⟨59, true, (14347/40000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (15069093981/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 6, 9, 10, 11, 15, 16, 35, 38, 41, 43, 44, 47, 48, 49, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 39, [2], ⟨134, false, (333803/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [13, 14, 20, 22, 8, 7, 9], ⟨468, true, (29889/250000)⟩⟩]
def state73 : List Endpoint := [⟨468, true, (29889/250000)⟩, ⟨134, false, (333803/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-14347/40000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-431221/1000000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((333803/500000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-443301/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((28753/40000),[]), (1,[3, 12])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-29889/250000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-113633/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-92593/250000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor22 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-3807/40000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
  · have he := hb (⟨59, true, (14347/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((14347/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨235, true, (431221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((431221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (333803/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((333803/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (443301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((443301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (11247/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((11247/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨468, true, (29889/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((29889/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (113633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((113633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (92593/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((92593/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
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
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (3807/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((3807/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((76503/500000),(166501/500000)), ((97587/500000),(372939/1000000)), ((125279/200000),(788751/1000000)), ((462211/1000000),(593243/1000000)), ((610931/1000000),(788751/1000000)), ((1027/1600),(837877/1000000)), ((161707/1000000),(141693/500000)), ((214833/500000),(116339/200000)), ((114363/200000),(356953/500000)), ((699467/1000000),(419689/500000)), ((866383/1000000),1), ((76503/500000),(344317/1000000)), ((43023/200000),(376309/1000000)), ((829411/1000000),1)]

def box0 : Box := [((124453/1000000),(92179/200000)), ((123831/1000000),(439879/1000000)), ((138763/250000),(8711/10000)), ((42457/100000),(84593/100000)), ((533999/1000000),(8711/10000)), ((35491/62500),(437731/500000)), ((123829/1000000),(48651/125000)), ((355647/1000000),(322139/500000)), ((13577/31250),(220/251)), ((33453/62500),(220/251)), ((14609/20000),1), ((124453/1000000),(31657/55000)), ((156569/1000000),(230721/500000)), ((368129/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124453/1000000)⟩, ⟨1,4,true,(533999/1000000)⟩, ⟨1,12,false,(230721/500000)⟩, ⟨2,11,true,(124453/1000000)⟩, ⟨3,1,false,(439879/1000000)⟩, ⟨3,2,true,(138763/250000)⟩, ⟨4,12,true,(156569/1000000)⟩, ⟨5,10,true,(14609/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124453/1000000),(92179/200000)), ((123831/1000000),(439879/1000000)), ((138763/250000),(8711/10000)), ((42457/100000),(654069/1000000)), ((533999/1000000),(8711/10000)), ((35491/62500),(173969/200000)), ((62383/500000),(48651/125000)), ((355647/1000000),(322139/500000)), ((13577/31250),(220/251)), ((33453/62500),(220/251)), ((14609/20000),1), ((124453/1000000),(517617/1000000)), ((156569/1000000),(220773/500000)), ((752289/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(747569/1000000)⟩, ⟨7,11,false,(555049/1000000)⟩, ⟨8,3,false,(654069/1000000)⟩, ⟨8,12,false,(220773/500000)⟩, ⟨9,5,false,(173969/200000)⟩, ⟨9,13,true,(752289/1000000)⟩, ⟨10,11,false,(517617/1000000)⟩, ⟨11,6,true,(62383/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124453/1000000),(28341/62500)), ((123831/1000000),(439879/1000000)), ((138763/250000),(8711/10000)), ((42457/100000),(654069/1000000)), ((533999/1000000),(8711/10000)), ((35491/62500),(173969/200000)), ((62383/500000),(43493/125000)), ((355647/1000000),(319249/500000)), ((255911/500000),(7781/10000)), ((310527/500000),(220/251)), ((14609/20000),1), ((124453/1000000),(517617/1000000)), ((156569/1000000),(220773/500000)), ((752289/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(319249/500000)⟩, ⟨13,9,true,(555899/1000000)⟩, ⟨14,8,true,(222421/500000)⟩, ⟨15,6,false,(43493/125000)⟩, ⟨16,8,false,(7781/10000)⟩, ⟨17,9,true,(310527/500000)⟩, ⟨18,8,true,(255911/500000)⟩, ⟨19,0,false,(28341/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124453/1000000),(28341/62500)), ((123831/1000000),(431253/1000000)), ((138763/250000),(412201/500000)), ((42457/100000),(654069/1000000)), ((533999/1000000),(412201/500000)), ((35491/62500),(107593/125000)), ((62383/500000),(43493/125000)), ((356617/1000000),(319249/500000)), ((255911/500000),(7781/10000)), ((310527/500000),(220/251)), ((211/250),1), ((124453/1000000),(6954/15625)), ((156569/1000000),(220773/500000)), ((752289/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,true,(356617/1000000)⟩, ⟨20,1,false,(431253/1000000)⟩, ⟨21,10,true,(370861/500000)⟩, ⟨22,10,true,(211/250)⟩, ⟨23,2,false,(412201/500000)⟩, ⟨23,11,false,(6954/15625)⟩, ⟨24,4,false,(412201/500000)⟩, ⟨25,5,false,(107593/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((133219/1000000),(107229/250000)), ((78459/500000),(431253/1000000)), ((138763/250000),(412201/500000)), ((425779/1000000),(654069/1000000)), ((57037/100000),(412201/500000)), ((284413/500000),(107593/125000)), ((62383/500000),(43493/125000)), ((356617/1000000),(319249/500000)), ((255911/500000),(7781/10000)), ((310527/500000),(220/251)), ((211/250),1), ((124453/1000000),(6954/15625)), ((156569/1000000),(220773/500000)), ((752289/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,true,(31577/250000)⟩, ⟨27,5,true,(284413/500000)⟩, ⟨28,3,true,(425779/1000000)⟩, ⟨29,0,false,(107229/250000)⟩, ⟨29,4,true,(134431/250000)⟩, ⟨0,0,true,(133219/1000000)⟩, ⟨30,1,true,(78459/500000)⟩, ⟨1,4,true,(57037/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133219/1000000),(107229/250000)), ((78459/500000),(393181/1000000)), ((588139/1000000),(819327/1000000)), ((425779/1000000),(6239/10000)), ((57037/100000),(412201/500000)), ((284413/500000),(107593/125000)), ((62383/500000),(43493/125000)), ((356617/1000000),(319249/500000)), ((255911/500000),(7781/10000)), ((310527/500000),(220/251)), ((211/250),1), ((139329/1000000),(85653/200000)), ((3849/20000),(410601/1000000)), ((752289/1000000),1)]
def cutGroup5 : List Cut := [⟨1,12,false,(410601/1000000)⟩, ⟨2,11,true,(139329/1000000)⟩, ⟨3,1,false,(393181/1000000)⟩, ⟨3,2,true,(588139/1000000)⟩, ⟨4,12,true,(3849/20000)⟩, ⟨5,2,false,(819327/1000000)⟩, ⟨5,11,false,(85653/200000)⟩, ⟨8,3,false,(6239/10000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133219/1000000),(107229/250000)), ((78459/500000),(393181/1000000)), ((588139/1000000),(819327/1000000)), ((425779/1000000),(6239/10000)), ((57037/100000),(412201/500000)), ((284413/500000),(852837/1000000)), ((69311/500000),(6213/20000)), ((356617/1000000),(604809/1000000)), ((255911/500000),(7781/10000)), ((310527/500000),(86783/100000)), ((211/250),1), ((139329/1000000),(85653/200000)), ((3849/20000),(41049/100000)), ((782289/1000000),1)]
def cutGroup6 : List Cut := [⟨8,12,false,(41049/100000)⟩, ⟨9,5,false,(852837/1000000)⟩, ⟨9,13,true,(782289/1000000)⟩, ⟨11,6,true,(25847/200000)⟩, ⟨12,7,false,(604809/1000000)⟩, ⟨31,9,false,(86783/100000)⟩, ⟨32,6,true,(69311/500000)⟩, ⟨15,6,false,(6213/20000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((35099/250000),(194657/500000)), ((78459/500000),(393181/1000000)), ((588139/1000000),(819327/1000000)), ((220619/500000),(6239/10000)), ((57037/100000),(819327/1000000)), ((284413/500000),(852837/1000000)), ((69311/500000),(6213/20000)), ((12243/31250),(604809/1000000)), ((108843/200000),(182683/250000)), ((82477/125000),(86783/100000)), ((211/250),1), ((139329/1000000),(85653/200000)), ((3849/20000),(41049/100000)), ((782289/1000000),1)]
def cutGroup7 : List Cut := [⟨16,8,false,(182683/250000)⟩, ⟨17,9,true,(82477/125000)⟩, ⟨18,8,true,(108843/200000)⟩, ⟨19,0,false,(194657/500000)⟩, ⟨19,7,true,(12243/31250)⟩, ⟨33,4,false,(819327/1000000)⟩, ⟨20,3,true,(220619/500000)⟩, ⟨34,0,true,(35099/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((71457/500000),(194657/500000)), ((97587/500000),(393181/1000000)), ((588139/1000000),(161531/200000)), ((220619/500000),(6239/10000)), ((57037/100000),(161531/200000)), ((120797/200000),(848831/1000000)), ((69311/500000),(6213/20000)), ((12243/31250),(604809/1000000)), ((108843/200000),(182683/250000)), ((82477/125000),(86783/100000)), ((211/250),1), ((35099/250000),(24881/62500)), ((3849/20000),(41049/100000)), ((782289/1000000),1)]
def cutGroup8 : List Cut := [⟨35,11,true,(35099/250000)⟩, ⟨23,2,false,(161531/200000)⟩, ⟨23,11,false,(24881/62500)⟩, ⟨24,4,false,(161531/200000)⟩, ⟨25,5,false,(848831/1000000)⟩, ⟨27,5,true,(120797/200000)⟩, ⟨0,0,true,(71457/500000)⟩, ⟨30,1,true,(97587/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((71457/500000),(194657/500000)), ((97587/500000),(188217/500000)), ((125279/200000),(802991/1000000)), ((220619/500000),(6239/10000)), ((610931/1000000),(161531/200000)), ((120797/200000),(848831/1000000)), ((69311/500000),(6213/20000)), ((12243/31250),(604809/1000000)), ((108843/200000),(182683/250000)), ((82477/125000),(86783/100000)), ((211/250),1), ((151841/1000000),(24881/62500)), ((43023/200000),(194587/500000)), ((197809/250000),1)]
def cutGroup9 : List Cut := [⟨1,4,true,(610931/1000000)⟩, ⟨1,12,false,(194587/500000)⟩, ⟨1,13,true,(197809/250000)⟩, ⟨2,11,true,(151841/1000000)⟩, ⟨3,1,false,(188217/500000)⟩, ⟨3,2,true,(125279/200000)⟩, ⟨4,12,true,(43023/200000)⟩, ⟨5,2,false,(802991/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((71457/500000),(194657/500000)), ((97587/500000),(188217/500000)), ((125279/200000),(802991/1000000)), ((220619/500000),(593243/1000000)), ((610931/1000000),(161531/200000)), ((613503/1000000),(843049/1000000)), ((69311/500000),(6213/20000)), ((12243/31250),(116339/200000)), ((108843/200000),(182683/250000)), ((82477/125000),(86783/100000)), ((866383/1000000),1), ((151841/1000000),(187487/500000)), ((43023/200000),(376309/1000000)), ((824609/1000000),1)]
def cutGroup10 : List Cut := [⟨5,10,true,(866383/1000000)⟩, ⟨5,11,false,(187487/500000)⟩, ⟨8,3,false,(593243/1000000)⟩, ⟨8,12,false,(376309/1000000)⟩, ⟨9,5,false,(843049/1000000)⟩, ⟨9,13,true,(824609/1000000)⟩, ⟨12,5,true,(613503/1000000)⟩, ⟨12,7,false,(116339/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((71457/500000),(387073/1000000)), ((97587/500000),(188217/500000)), ((125279/200000),(802991/1000000)), ((220619/500000),(593243/1000000)), ((610931/1000000),(161531/200000)), ((613503/1000000),(843049/1000000)), ((161707/1000000),(141693/500000)), ((12243/31250),(116339/200000)), ((562497/1000000),(356953/500000)), ((699467/1000000),(419689/500000)), ((866383/1000000),1), ((151841/1000000),(187487/500000)), ((43023/200000),(376309/1000000)), ((824609/1000000),1)]
def cutGroup11 : List Cut := [⟨31,9,false,(419689/500000)⟩, ⟨36,6,true,(76577/500000)⟩, ⟨14,8,true,(562497/1000000)⟩, ⟨32,6,true,(161707/1000000)⟩, ⟨15,6,false,(141693/500000)⟩, ⟨16,8,false,(356953/500000)⟩, ⟨17,9,true,(699467/1000000)⟩, ⟨18,0,false,(387073/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((76503/500000),(166501/500000)), ((97587/500000),(372939/1000000)), ((125279/200000),(802991/1000000)), ((462211/1000000),(593243/1000000)), ((610931/1000000),(802991/1000000)), ((613503/1000000),(843049/1000000)), ((161707/1000000),(141693/500000)), ((214833/500000),(116339/200000)), ((114363/200000),(356953/500000)), ((699467/1000000),(419689/500000)), ((866383/1000000),1), ((151841/1000000),(187487/500000)), ((43023/200000),(376309/1000000)), ((829411/1000000),1)]
def cutGroup12 : List Cut := [⟨18,8,true,(114363/200000)⟩, ⟨18,13,true,(829411/1000000)⟩, ⟨19,0,false,(166501/500000)⟩, ⟨19,7,true,(214833/500000)⟩, ⟨33,4,false,(802991/1000000)⟩, ⟨20,1,false,(372939/1000000)⟩, ⟨20,3,true,(462211/1000000)⟩, ⟨34,0,true,(76503/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨35,11,true,(76503/500000)⟩, ⟨23,2,false,(788751/1000000)⟩, ⟨23,11,false,(344317/1000000)⟩, ⟨24,4,false,(788751/1000000)⟩, ⟨25,5,false,(837877/1000000)⟩, ⟨27,5,true,(1027/1600)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  exact coordinate_bounds p hbox hs hstate73


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,5,6) true, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-83993476461/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((28526363631/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-40270766861/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-61884239941/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-93300266151/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-1467376083/5000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-118166095253/500000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-45212323581/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-378274214133/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-112859128011/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-227747059809/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-160349454421/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-8350341713/25000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-45255918099/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-289554303/31250000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-8467973073/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-64324507419/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((23093998003/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((43199850747/500000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-719075057/5000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-115150658133/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((11849953341/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) false) :: tb21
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
  exact ht23

def seeds : List Endpoint := [⟨157, false, (56227902087/250000000000)⟩, ⟨459, false, (68906377293/200000000000)⟩, ⟨145, false, (31239697479/62500000000)⟩, ⟨359, false, (143409/250000)⟩, ⟨259, false, (143409/250000)⟩, ⟨125, false, (180334577781/250000000000)⟩, ⟨123, false, (497344516029/1000000000000)⟩, ⟨235, false, (593577/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (76679758759/125000000000)⟩, ⟨349, true, (365847473601/1000000000000)⟩, ⟨134, true, (31260302521/62500000000)⟩, ⟨345, true, (211249/1000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (378274214133/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (739260839/1600000000)⟩, ⟨249, true, (518092062161/1000000000000)⟩, ⟨246, true, (1467376083/5000000000)⟩, ⟨124, true, (35929455469/62500000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (56227902087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((56227902087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (68906377293/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((68906377293/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31239697479/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31239697479/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (143409/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((143409/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (143409/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((143409/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (180334577781/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((180334577781/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (497344516029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((497344516029/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (593577/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((593577/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (76679758759/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-76679758759/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (365847473601/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-365847473601/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (31260302521/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-31260302521/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (211249/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-211249/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (378274214133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-378274214133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (739260839/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-739260839/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (518092062161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-518092062161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (1467376083/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-1467376083/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (35929455469/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-35929455469/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (-1,[357, 249]), (-1,[257, 349]), (1,[237, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 20, 12], ⟨237, false, (407577/1000000)⟩⟩, ⟨.polynomial 1, [22, 13, 21, 14, 1], ⟨235, true, (13897/31250)⟩⟩, ⟨.polynomial 1, [23, 14, 22, 15, 9], ⟨157, true, (84251/500000)⟩⟩, ⟨.polynomial 2, [27, 14, 22, 18, 9], ⟨146, true, (3141/15625)⟩⟩, ⟨.polynomial 3, [22, 12, 21, 1, 9], ⟨179, true, (113943/1000000)⟩⟩, ⟨.polynomial 4, [27, 13, 22, 15, 9], ⟨149, true, (54923/250000)⟩⟩, ⟨.polynomial 5, [1, 22, 15, 19, 0, 18, 9], ⟨147, true, (177031/1000000)⟩⟩, ⟨.polynomial 6, [6, 9, 19, 31, 27, 22, 0], ⟨235, false, (18313/31250)⟩⟩]
def state0 : List Endpoint := [⟨235, false, (18313/31250)⟩, ⟨147, true, (177031/1000000)⟩, ⟨149, true, (54923/250000)⟩, ⟨179, true, (113943/1000000)⟩, ⟨146, true, (3141/15625)⟩, ⟨157, true, (84251/500000)⟩, ⟨235, true, (13897/31250)⟩, ⟨237, false, (407577/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [6, 17, 20, 30, 28, 22, 9], ⟨237, true, (179321/500000)⟩⟩, ⟨.polynomial 8, [32, 28, 5], ⟨124, true, (587499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,1, false⟩, [2, 22, 30, 1, 0, 25, 12], ⟨147, false, (84289/500000)⟩⟩]
def state1 : List Endpoint := [⟨147, false, (84289/500000)⟩, ⟨124, true, (587499/1000000)⟩, ⟨237, true, (179321/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 4) (u := 0) (low := (177031/1000000)) (high := (84289/500000))
    hstate1 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hAPS hBFQ hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hAPS hBFQ hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Rmpmmmppp
