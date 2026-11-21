module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRmpmmm

/-! The scalar contradiction of the AB/EF route Rmpmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmppm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-188027321233/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1062915938393/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-37202491367/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11947651129/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1818617873/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((36470030849/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-53123859599/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (412780805903/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((412780805903/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (911663369/1718750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((911663369/1718750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (17566506281/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17566506281/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (437709/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437709/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (80749755143/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((80749755143/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1565492299277/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1565492299277/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20777276967/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20777276967/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (434169481491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((434169481491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54553012523/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54553012523/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (164018841869/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((164018841869/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375667/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375667/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (163465108711/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((163465108711/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (35049/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((35049/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (746491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((746491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (184427270851/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((184427270851/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437709/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437709/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (415466672353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((415466672353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (3043730616239/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((3043730616239/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109568624613/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109568624613/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13683493719/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13683493719/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62291/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62291/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (14838813009/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-14838813009/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 61, 71, 64, 17], ⟨15, true, (53971/500000)⟩⟩, ⟨.polynomial 1, [70, 60, 69, 66, 17], ⟨56, true, (121219/1000000)⟩⟩, ⟨.polynomial 2, [78, 51, 75, 59, 23], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [79, 40, 75, 57, 16], ⟨38, true, (48707/500000)⟩⟩, ⟨.polynomial 4, [60, 46, 58, 47, 8], ⟨234, true, (96621/1000000)⟩⟩, ⟨.polynomial 4, [61, 47, 59, 48, 19], ⟨138, true, (50981/500000)⟩⟩, ⟨.polynomial 5, [59, 33, 58, 36, 7], ⟨247, true, (33043/250000)⟩⟩, ⟨.polynomial 6, [50, 34, 48, 37, 8], ⟨347, true, (12569/100000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (12569/100000)⟩, ⟨247, true, (33043/250000)⟩, ⟨138, true, (50981/500000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨38, true, (48707/500000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨56, true, (121219/1000000)⟩, ⟨15, true, (53971/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [83, 46, 80, 59, 21], ⟨57, true, (120437/1000000)⟩⟩, ⟨.polynomial 8, [81, 35, 8, 45, 14], ⟨59, true, (3379/31250)⟩⟩, ⟨.polynomial 9, [81, 39, 71, 53, 13], ⟨14, true, (17183/100000)⟩⟩, ⟨.polynomial 10, [64, 46, 59, 54, 23], ⟨146, true, (129379/1000000)⟩⟩, ⟨.polynomial 11, [68, 41, 58, 55, 22], ⟨139, true, (229143/1000000)⟩⟩, ⟨.polynomial 12, [9, 44, 78, 55, 29], ⟨358, true, (24649/250000)⟩⟩, ⟨.polynomial 13, [11, 40, 60, 50, 17], ⟨259, true, (129707/1000000)⟩⟩, ⟨.polynomial 14, [41, 91, 61, 87, 0, 86, 32], ⟨125, true, (142229/500000)⟩⟩]
def state1 : List Endpoint := [⟨125, true, (142229/500000)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨139, true, (229143/1000000)⟩, ⟨146, true, (129379/1000000)⟩, ⟨14, true, (17183/100000)⟩, ⟨59, true, (3379/31250)⟩, ⟨57, true, (120437/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [64, 82, 61, 5, 62, 84, 38], ⟨169, true, (1537/15625)⟩⟩, ⟨.polynomial 16, [52, 82, 51, 16, 11, 15, 35], ⟨168, true, (6207/62500)⟩⟩, ⟨.polynomial 17, [48, 3, 45, 2, 47, 69, 29], ⟨179, true, (46713/500000)⟩⟩, ⟨.polynomial 18, [91, 64, 55, 93, 9, 74, 36], ⟨256, true, (59969/500000)⟩⟩, ⟨.polynomial 19, [63, 65, 49, 75, 61, 68, 23], ⟨246, true, (67113/500000)⟩⟩, ⟨.polynomial 20, [47, 75, 8, 71, 57, 68, 26], ⟨289, true, (171827/1000000)⟩⟩, ⟨.polynomial 21, [90, 0, 81, 74, 89, 67, 42], ⟨468, true, (122647/1000000)⟩⟩, ⟨.polynomial 22, [71, 64, 6, 18, 68, 66, 30], ⟨346, true, (133809/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (133809/1000000)⟩, ⟨468, true, (122647/1000000)⟩, ⟨289, true, (171827/1000000)⟩, ⟨246, true, (67113/500000)⟩, ⟨256, true, (59969/500000)⟩, ⟨179, true, (46713/500000)⟩, ⟨168, true, (6207/62500)⟩, ⟨169, true, (1537/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [81, 54, 62, 77, 75, 67, 26], ⟨237, true, (4929/25000)⟩⟩, ⟨.polynomial 24, [76, 54, 48, 78, 10, 55, 27], ⟨279, true, (2284/15625)⟩⟩, ⟨.polynomial 25, [65, 56, 51, 69, 64, 14, 28], ⟨367, true, (70003/500000)⟩⟩, ⟨.polynomial 26, [26, 55, 89, 59, 92, 57, 27], ⟨47, true, (15221/125000)⟩⟩, ⟨.polynomial 27, [81, 51, 57, 79, 74, 60, 37], ⟨157, true, (55309/500000)⟩⟩, ⟨.polynomial 28, [103, 27, 9], ⟨25, true, (334157/1000000)⟩⟩, ⟨.polynomial 29, [100, 98, 6], ⟨34, true, (319809/1000000)⟩⟩, ⟨.polynomial 30, [101, 91, 4], ⟨37, true, (163003/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (163003/500000)⟩, ⟨34, true, (319809/1000000)⟩, ⟨25, true, (334157/1000000)⟩, ⟨157, true, (55309/500000)⟩, ⟨47, true, (15221/125000)⟩, ⟨367, true, (70003/500000)⟩, ⟨279, true, (2284/15625)⟩, ⟨237, true, (4929/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (163003/500000)⟩, ⟨34, true, (319809/1000000)⟩, ⟨25, true, (334157/1000000)⟩, ⟨157, true, (55309/500000)⟩, ⟨47, true, (15221/125000)⟩, ⟨279, true, (2284/15625)⟩, ⟨237, true, (4929/25000)⟩, ⟨468, true, (122647/1000000)⟩, ⟨246, true, (67113/500000)⟩, ⟨256, true, (59969/500000)⟩, ⟨179, true, (46713/500000)⟩, ⟨168, true, (6207/62500)⟩, ⟨169, true, (1537/15625)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨59, true, (3379/31250)⟩, ⟨57, true, (120437/1000000)⟩, ⟨347, true, (12569/100000)⟩, ⟨247, true, (33043/250000)⟩, ⟨56, true, (121219/1000000)⟩, ⟨15, true, (53971/500000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 17, 18, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 59, 62, 63, 64, 65, 67, 68, 70, 72, 74, 75, 76, 77, 80, 83, 85, 86, 90, 91, 93, 95, 97, 100, 102, 103, 104, 106, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [4, 16, 48], ⟨45, true, (67041/200000)⟩⟩, ⟨.polynomial 32, [68, 64, 8], ⟨48, true, (308647/1000000)⟩⟩, ⟨.polynomial 33, [67, 65, 13], ⟨18, true, (4458/15625)⟩⟩, ⟨.polynomial 34, [9, 62, 55], ⟨235, true, (9579/25000)⟩⟩, ⟨.polynomial 35, [22, 9, 49], ⟨249, true, (92837/250000)⟩⟩, ⟨.polynomial 36, [63, 62, 17], ⟨129, true, (17773/62500)⟩⟩, ⟨.polynomial 37, [23, 55, 51], ⟨349, true, (31169/100000)⟩⟩, ⟨.polynomial 38, [55, 53, 10], ⟨145, true, (148309/500000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (148309/500000)⟩, ⟨349, true, (31169/100000)⟩, ⟨129, true, (17773/62500)⟩, ⟨249, true, (92837/250000)⟩, ⟨235, true, (9579/25000)⟩, ⟨18, true, (4458/15625)⟩, ⟨48, true, (308647/1000000)⟩, ⟨45, true, (67041/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [54, 53, 18], ⟨149, true, (139713/500000)⟩⟩, ⟨.polynomial 40, [5, 40], ⟨234, true, (124723/1000000)⟩⟩, ⟨.polynomial 41, [2], ⟨134, false, (351691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [52, 19, 78, 82, 75, 5, 2], ⟨169, true, (1799/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [52, 69, 74, 83, 13, 2, 5], ⟨346, true, (188927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 70, 75, 84, 83, 9, 64], ⟨356, true, (73249/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [54, 71, 76, 85, 30, 73, 56], ⟨567, true, (9761/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 2, 82, 83, 35, 68, 7], ⟨156, true, (16603/100000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (16603/100000)⟩, ⟨567, true, (9761/100000)⟩, ⟨356, true, (73249/200000)⟩, ⟨346, true, (188927/1000000)⟩, ⟨169, true, (1799/12500)⟩, ⟨134, false, (351691/500000)⟩, ⟨234, true, (124723/1000000)⟩, ⟨149, true, (139713/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 2, 35, 84, 14, 70, 63], ⟨468, true, (183219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [55, 3, 36, 85, 83, 31], ⟨568, true, (151999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 70, 34, 18, 16, 72, 65], ⟨478, true, (115909/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [55, 2, 82, 86, 18, 85], ⟨56, true, (128221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [55, 2, 83, 0, 92, 16, 81], ⟨236, true, (30949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [54, 73, 80, 27, 23, 91], ⟨57, true, (25453/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 72, 80, 1, 40, 39, 68], ⟨467, true, (51593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 73, 81, 2, 18, 16, 14], ⟨469, true, (297029/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (297029/1000000)⟩, ⟨467, true, (51593/500000)⟩, ⟨57, true, (25453/200000)⟩, ⟨236, true, (30949/250000)⟩, ⟨56, true, (128221/1000000)⟩, ⟨478, true, (115909/1000000)⟩, ⟨568, true, (151999/500000)⟩, ⟨468, true, (183219/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [56, 74, 82, 3, 37, 75, 68], ⟨569, true, (124569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 73, 84, 43, 19, 16, 69], ⟨179, true, (1799/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [57, 74, 85, 44, 83, 2, 1], ⟨679, true, (63273/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 15, 84, 85, 17, 82, 20], ⟨346, true, (8257/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 31, 74, 76, 29, 98, 97], ⟨37, true, (355689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 32, 75, 77, 96, 9, 94], ⟨67, true, (98827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 33, 76, 78, 28, 96, 27], ⟨78, true, (178759/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 34, 77, 79, 14, 13, 42], ⟨678, true, (149687/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (149687/1000000)⟩, ⟨78, true, (178759/500000)⟩, ⟨67, true, (98827/1000000)⟩, ⟨37, true, (355689/1000000)⟩, ⟨346, true, (8257/40000)⟩, ⟨679, true, (63273/500000)⟩, ⟨179, true, (1799/12500)⟩, ⟨569, true, (124569/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨678, true, (149687/1000000)⟩, ⟨78, true, (178759/500000)⟩, ⟨67, true, (98827/1000000)⟩, ⟨37, true, (355689/1000000)⟩, ⟨346, true, (8257/40000)⟩, ⟨679, true, (63273/500000)⟩, ⟨179, true, (1799/12500)⟩, ⟨467, true, (51593/500000)⟩, ⟨57, true, (25453/200000)⟩, ⟨236, true, (30949/250000)⟩, ⟨56, true, (128221/1000000)⟩, ⟨478, true, (115909/1000000)⟩, ⟨468, true, (183219/1000000)⟩, ⟨156, true, (16603/100000)⟩, ⟨567, true, (9761/100000)⟩, ⟨169, true, (1799/12500)⟩, ⟨134, false, (351691/500000)⟩, ⟨234, true, (124723/1000000)⟩, ⟨349, true, (31169/100000)⟩, ⟨249, true, (92837/250000)⟩, ⟨235, true, (9579/25000)⟩, ⟨18, true, (4458/15625)⟩, ⟨47, true, (15221/125000)⟩, ⟨279, true, (2284/15625)⟩, ⟨256, true, (59969/500000)⟩, ⟨358, true, (24649/250000)⟩, ⟨59, true, (3379/31250)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 25, 27, 28, 29, 36, 37, 41, 46, 47, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [28, 6, 49, 50, 63, 19], ⟨247, true, (37091/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [29, 7, 50, 51, 59, 19], ⟨347, true, (65711/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [30, 8, 51, 52, 31, 50], ⟨157, false, (69741/200000)⟩⟩, ⟨.polynomial 42, [5, 17], ⟨35, true, (703287/1000000)⟩⟩, ⟨.polynomial 43, [6, 18], ⟨58, true, (703287/1000000)⟩⟩, ⟨.polynomial 44, [76, 15, 29], ⟨25, true, (341159/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 10], ⟨34, true, (15697/40000)⟩⟩, ⟨.polynomial 46, [29, 15, 59], ⟨45, true, (342033/1000000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (342033/1000000)⟩, ⟨34, true, (15697/40000)⟩, ⟨25, true, (341159/1000000)⟩, ⟨58, true, (703287/1000000)⟩, ⟨35, true, (703287/1000000)⟩, ⟨157, false, (69741/200000)⟩, ⟨347, true, (65711/500000)⟩, ⟨247, true, (37091/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [76, 73, 20], ⟨48, true, (369219/1000000)⟩⟩, ⟨.polynomial 48, [18, 70, 63], ⟨123, true, (77449/250000)⟩⟩, ⟨.polynomial 49, [9, 33, 59], ⟨249, true, (19377/50000)⟩⟩, ⟨.polynomial 50, [35, 72, 24], ⟨125, true, (47371/125000)⟩⟩, ⟨.polynomial 51, [73, 72, 27], ⟨129, true, (1031/3125)⟩⟩, ⟨.polynomial 52, [11, 66, 62], ⟨349, true, (158711/500000)⟩⟩, ⟨.polynomial 53, [64, 63, 20], ⟨149, true, (1031/3125)⟩⟩, ⟨.polynomial 54, [22, 64, 20], ⟨469, true, (80683/250000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (80683/250000)⟩, ⟨149, true, (1031/3125)⟩, ⟨349, true, (158711/500000)⟩, ⟨129, true, (1031/3125)⟩, ⟨125, true, (47371/125000)⟩, ⟨249, true, (19377/50000)⟩, ⟨123, true, (77449/250000)⟩, ⟨48, true, (369219/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [30, 63, 16], ⟨568, true, (340297/1000000)⟩⟩, ⟨.polynomial 0, [13, 83, 87, 43, 59], ⟨15, true, (114007/1000000)⟩⟩, ⟨.polynomial 1, [10, 83, 86, 13, 59], ⟨56, true, (32557/250000)⟩⟩, ⟨.polynomial 3, [91, 44, 15, 83, 57], ⟨38, true, (12407/125000)⟩⟩, ⟨.polynomial 4, [10, 77, 84, 78, 59], ⟨138, true, (53171/500000)⟩⟩, ⟨.polynomial 5, [84, 70, 10, 71, 49], ⟨247, true, (151203/1000000)⟩⟩, ⟨.polynomial 6, [80, 71, 8, 72, 50], ⟨347, true, (132427/1000000)⟩⟩, ⟨.polynomial 7, [17, 79, 19, 85, 61], ⟨57, true, (129281/1000000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (129281/1000000)⟩, ⟨347, true, (132427/1000000)⟩, ⟨247, true, (151203/1000000)⟩, ⟨138, true, (53171/500000)⟩, ⟨38, true, (12407/125000)⟩, ⟨56, true, (32557/250000)⟩, ⟨15, true, (114007/1000000)⟩, ⟨568, true, (340297/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [20, 72, 6, 79, 55], ⟨59, true, (13881/125000)⟩⟩, ⟨.polynomial 56, [45, 73, 13, 80, 56], ⟨259, true, (161483/1000000)⟩⟩, ⟨.polynomial 11, [16, 11, 13, 84, 61], ⟨139, true, (70651/250000)⟩⟩, ⟨.polynomial 12, [7, 78, 22, 84, 68], ⟨358, true, (99983/1000000)⟩⟩, ⟨.polynomial 57, [13, 97, 1, 96, 14, 95, 44], ⟨69, true, (24591/200000)⟩⟩, ⟨.polynomial 18, [25, 89, 84, 100, 4, 38, 71], ⟨256, true, (125371/1000000)⟩⟩, ⟨.polynomial 19, [88, 90, 15, 39, 16, 91, 60], ⟨246, true, (5031/31250)⟩⟩, ⟨.polynomial 23, [51, 81, 87, 94, 93, 89, 60], ⟨237, true, (26799/125000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (26799/125000)⟩, ⟨246, true, (5031/31250)⟩, ⟨256, true, (125371/1000000)⟩, ⟨69, true, (24591/200000)⟩, ⟨358, true, (99983/1000000)⟩, ⟨139, true, (70651/250000)⟩, ⟨259, true, (161483/1000000)⟩, ⟨59, true, (13881/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [94, 17, 78, 95, 6, 82, 61], ⟨279, true, (79929/500000)⟩⟩, ⟨.polynomial 26, [15, 44, 54, 85, 28, 83, 60], ⟨47, true, (31843/250000)⟩⟩, ⟨.polynomial 27, [97, 80, 19, 96, 21, 86, 68], ⟨157, true, (4861/40000)⟩⟩, ⟨.polynomial 58, [7, 102, 30, 89, 15, 48, 78], ⟨168, true, (651/6250)⟩⟩, ⟨.polynomial 59, [53, 51, 94, 96, 26, 20, 71], ⟨369, true, (36353/200000)⟩⟩, ⟨.polynomial 28, [108, 18, 7], ⟨25, true, (348599/1000000)⟩⟩, ⟨.polynomial 60, [107, 9, 1], ⟨39, true, (9943/25000)⟩⟩, ⟨.polynomial 31, [5, 15, 91], ⟨45, true, (349653/1000000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (349653/1000000)⟩, ⟨39, true, (9943/25000)⟩, ⟨25, true, (348599/1000000)⟩, ⟨369, true, (36353/200000)⟩, ⟨168, true, (651/6250)⟩, ⟨157, true, (4861/40000)⟩, ⟨47, true, (31843/250000)⟩, ⟨279, true, (79929/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨45, true, (349653/1000000)⟩, ⟨39, true, (9943/25000)⟩, ⟨25, true, (348599/1000000)⟩, ⟨168, true, (651/6250)⟩, ⟨157, true, (4861/40000)⟩, ⟨47, true, (31843/250000)⟩, ⟨279, true, (79929/500000)⟩, ⟨237, true, (26799/125000)⟩, ⟨246, true, (5031/31250)⟩, ⟨256, true, (125371/1000000)⟩, ⟨69, true, (24591/200000)⟩, ⟨358, true, (99983/1000000)⟩, ⟨259, true, (161483/1000000)⟩, ⟨59, true, (13881/125000)⟩, ⟨57, true, (129281/1000000)⟩, ⟨347, true, (132427/1000000)⟩, ⟨247, true, (151203/1000000)⟩, ⟨138, true, (53171/500000)⟩, ⟨56, true, (32557/250000)⟩, ⟨15, true, (114007/1000000)⟩, ⟨568, true, (340297/1000000)⟩, ⟨149, true, (1031/3125)⟩, ⟨129, true, (1031/3125)⟩, ⟨48, true, (369219/1000000)⟩, ⟨34, true, (15697/40000)⟩, ⟨58, true, (703287/1000000)⟩, ⟨35, true, (703287/1000000)⟩, ⟨157, false, (69741/200000)⟩, ⟨78, true, (178759/500000)⟩, ⟨37, true, (355689/1000000)⟩, ⟨156, true, (16603/100000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 31, 33, 35, 36, 37, 41, 43, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [71, 69, 3], ⟨18, true, (3627/12500)⟩⟩, ⟨.polynomial 34, [8, 67, 61], ⟨235, true, (50049/125000)⟩⟩, ⟨.polynomial 35, [18, 8, 55], ⟨249, true, (404061/1000000)⟩⟩, ⟨.polynomial 61, [12, 68, 33], ⟨125, true, (384401/1000000)⟩⟩, ⟨.polynomial 37, [19, 61, 57], ⟨349, true, (318427/1000000)⟩⟩, ⟨.polynomial 38, [61, 59, 9], ⟨145, true, (12301/40000)⟩⟩, ⟨.polynomial 40, [4, 46], ⟨234, true, (32583/250000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (27699/40000)⟩⟩]
def state13 : List Endpoint := [⟨134, false, (27699/40000)⟩, ⟨234, true, (32583/250000)⟩, ⟨145, true, (12301/40000)⟩, ⟨349, true, (318427/1000000)⟩, ⟨125, true, (384401/1000000)⟩, ⟨249, true, (404061/1000000)⟩, ⟨235, true, (50049/125000)⟩, ⟨18, true, (3627/12500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [57, 16, 80, 83, 27, 4, 2], ⟨156, true, (88267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 17, 81, 84, 79, 31, 30], ⟨169, true, (31373/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 74, 20, 85, 36, 8, 69], ⟨356, true, (47159/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 75, 21, 86, 25, 77, 61], ⟨567, true, (99097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 1, 30, 85, 35, 73, 67], ⟨468, true, (212039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 73, 27, 42, 36, 74, 68], ⟨478, true, (15293/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [59, 1, 83, 86, 14, 39], ⟨56, true, (65589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 35, 84, 0, 91, 13, 83], ⟨236, true, (201/1600)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (201/1600)⟩, ⟨56, true, (65589/500000)⟩, ⟨478, true, (15293/125000)⟩, ⟨468, true, (212039/1000000)⟩, ⟨567, true, (99097/1000000)⟩, ⟨356, true, (47159/125000)⟩, ⟨169, true, (31373/200000)⟩, ⟨156, true, (88267/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 67, 44, 30, 92, 14, 84], ⟨237, true, (109211/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [59, 77, 83, 0, 19, 43], ⟨57, true, (65101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [59, 76, 83, 2, 34, 33, 72], ⟨467, true, (106839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 77, 84, 3, 16, 14, 40], ⟨469, true, (166383/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 78, 85, 4, 32, 79, 72], ⟨569, true, (129073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 77, 87, 37, 43, 42, 73], ⟨179, true, (31373/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 78, 88, 38, 86, 2, 1], ⟨679, true, (133221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [60, 14, 88, 32, 91, 34, 40], ⟨368, true, (47897/500000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (47897/500000)⟩, ⟨679, true, (133221/1000000)⟩, ⟨179, true, (31373/200000)⟩, ⟨569, true, (129073/1000000)⟩, ⟨469, true, (166383/500000)⟩, ⟨467, true, (106839/1000000)⟩, ⟨57, true, (65101/500000)⟩, ⟨237, true, (109211/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [60, 77, 81, 39, 8, 32, 88], ⟨267, true, (26147/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 29, 79, 81, 49, 51, 99], ⟨37, true, (93429/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 30, 80, 82, 98, 11, 97], ⟨67, true, (24829/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 31, 81, 83, 50, 52, 26], ⟨78, true, (939/2500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 32, 82, 84, 15, 48, 31], ⟨678, true, (166549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [61, 7, 82, 83, 96, 26], ⟨247, true, (154099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [62, 8, 83, 84, 92, 25], ⟨347, true, (132603/1000000)⟩⟩, ⟨.polynomial 42, [4, 19], ⟨35, true, (705263/1000000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (705263/1000000)⟩, ⟨347, true, (132603/1000000)⟩, ⟨247, true, (154099/1000000)⟩, ⟨678, true, (166549/1000000)⟩, ⟨78, true, (939/2500)⟩, ⟨67, true, (24829/250000)⟩, ⟨37, true, (93429/250000)⟩, ⟨267, true, (26147/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨35, true, (705263/1000000)⟩, ⟨347, true, (132603/1000000)⟩, ⟨247, true, (154099/1000000)⟩, ⟨678, true, (166549/1000000)⟩, ⟨78, true, (939/2500)⟩, ⟨67, true, (24829/250000)⟩, ⟨37, true, (93429/250000)⟩, ⟨267, true, (26147/250000)⟩, ⟨368, true, (47897/500000)⟩, ⟨679, true, (133221/1000000)⟩, ⟨179, true, (31373/200000)⟩, ⟨467, true, (106839/1000000)⟩, ⟨57, true, (65101/500000)⟩, ⟨237, true, (109211/500000)⟩, ⟨236, true, (201/1600)⟩, ⟨56, true, (65589/500000)⟩, ⟨478, true, (15293/125000)⟩, ⟨468, true, (212039/1000000)⟩, ⟨567, true, (99097/1000000)⟩, ⟨356, true, (47159/125000)⟩, ⟨169, true, (31373/200000)⟩, ⟨156, true, (88267/500000)⟩, ⟨134, false, (27699/40000)⟩, ⟨234, true, (32583/250000)⟩, ⟨18, true, (3627/12500)⟩, ⟨39, true, (9943/25000)⟩, ⟨47, true, (31843/250000)⟩, ⟨279, true, (79929/500000)⟩, ⟨256, true, (125371/1000000)⟩, ⟨358, true, (99983/1000000)⟩, ⟨59, true, (13881/125000)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 31, 33, 37, 38, 41, 43, 45, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [5, 18], ⟨58, true, (705263/1000000)⟩⟩, ⟨.polynomial 44, [76, 16, 29], ⟨25, true, (349549/1000000)⟩⟩, ⟨.polynomial 62, [77, 7, 9], ⟨27, true, (37113/125000)⟩⟩, ⟨.polynomial 46, [29, 15, 59], ⟨45, true, (175287/500000)⟩⟩, ⟨.polynomial 47, [76, 73, 21], ⟨48, true, (398039/1000000)⟩⟩, ⟨.polynomial 63, [18, 71, 65], ⟨235, true, (202211/500000)⟩⟩, ⟨.polynomial 48, [20, 71, 64], ⟨123, true, (2493/8000)⟩⟩, ⟨.polynomial 49, [9, 34, 60], ⟨249, true, (406957/1000000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (406957/1000000)⟩, ⟨123, true, (2493/8000)⟩, ⟨235, true, (202211/500000)⟩, ⟨48, true, (398039/1000000)⟩, ⟨45, true, (175287/500000)⟩, ⟨27, true, (37113/125000)⟩, ⟨25, true, (349549/1000000)⟩, ⟨58, true, (705263/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [73, 72, 28], ⟨129, true, (68573/200000)⟩⟩, ⟨.polynomial 52, [10, 66, 62], ⟨349, true, (318603/1000000)⟩⟩, ⟨.polynomial 53, [64, 63, 20], ⟨149, true, (68573/200000)⟩⟩, ⟨.polynomial 54, [22, 64, 20], ⟨469, true, (16653/50000)⟩⟩, ⟨.polynomial 55, [30, 63, 15], ⟨568, true, (179323/500000)⟩⟩, ⟨.polynomial 0, [13, 83, 87, 43, 59], ⟨15, true, (57599/500000)⟩⟩, ⟨.polynomial 1, [10, 83, 86, 13, 59], ⟨56, true, (131539/1000000)⟩⟩, ⟨.polynomial 3, [91, 44, 15, 83, 57], ⟨38, true, (99673/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (99673/1000000)⟩, ⟨56, true, (131539/1000000)⟩, ⟨15, true, (57599/500000)⟩, ⟨568, true, (179323/500000)⟩, ⟨469, true, (16653/50000)⟩, ⟨149, true, (68573/200000)⟩, ⟨349, true, (318603/1000000)⟩, ⟨129, true, (68573/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [9, 77, 84, 78, 59], ⟨138, true, (53301/500000)⟩⟩, ⟨.polynomial 5, [84, 70, 9, 71, 50], ⟨247, true, (154607/1000000)⟩⟩, ⟨.polynomial 6, [80, 71, 8, 72, 51], ⟨347, true, (66317/500000)⟩⟩, ⟨.polynomial 7, [17, 79, 19, 85, 61], ⟨57, true, (32641/250000)⟩⟩, ⟨.polynomial 8, [20, 72, 6, 79, 56], ⟨59, true, (111637/1000000)⟩⟩, ⟨.polynomial 11, [14, 10, 12, 83, 61], ⟨139, true, (294411/1000000)⟩⟩, ⟨.polynomial 12, [6, 77, 21, 83, 67], ⟨358, true, (100281/1000000)⟩⟩, ⟨.polynomial 57, [12, 96, 1, 95, 13, 94, 45], ⟨69, true, (1027/8000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (1027/8000)⟩, ⟨358, true, (100281/1000000)⟩, ⟨139, true, (294411/1000000)⟩, ⟨59, true, (111637/1000000)⟩, ⟨57, true, (32641/250000)⟩, ⟨347, true, (66317/500000)⟩, ⟨247, true, (154607/1000000)⟩, ⟨138, true, (53301/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [24, 88, 83, 99, 3, 38, 70], ⟨256, true, (125921/1000000)⟩⟩, ⟨.polynomial 19, [87, 89, 14, 39, 15, 90, 60], ⟨246, true, (164383/1000000)⟩⟩, ⟨.polynomial 64, [85, 23, 5, 39, 51, 92, 73], ⟨279, true, (16473/100000)⟩⟩, ⟨.polynomial 65, [23, 35, 82, 100, 22, 46, 71], ⟨346, true, (219579/1000000)⟩⟩, ⟨.polynomial 26, [14, 44, 52, 84, 27, 82, 60], ⟨47, true, (64603/500000)⟩⟩, ⟨.polynomial 66, [22, 79, 7, 95, 20, 89, 60], ⟨239, true, (15817/62500)⟩⟩, ⟨.polynomial 27, [97, 80, 19, 96, 21, 86, 69], ⟨157, true, (62149/500000)⟩⟩, ⟨.polynomial 58, [8, 102, 30, 89, 15, 52, 78], ⟨168, true, (26419/250000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (26419/250000)⟩, ⟨157, true, (62149/500000)⟩, ⟨239, true, (15817/62500)⟩, ⟨47, true, (64603/500000)⟩, ⟨346, true, (219579/1000000)⟩, ⟨279, true, (16473/100000)⟩, ⟨246, true, (164383/1000000)⟩, ⟨256, true, (125921/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [55, 52, 94, 96, 25, 20, 72], ⟨369, true, (94493/500000)⟩⟩, ⟨.polynomial 29, [106, 105, 5], ⟨34, true, (405579/1000000)⟩⟩, ⟨.polynomial 60, [107, 10, 1], ⟨39, true, (410361/1000000)⟩⟩, ⟨.polynomial 31, [6, 15, 91], ⟨45, true, (35277/100000)⟩⟩, ⟨.polynomial 33, [107, 105, 4], ⟨18, true, (72919/250000)⟩⟩, ⟨.polynomial 35, [19, 10, 90], ⟨249, true, (412337/1000000)⟩⟩, ⟨.polynomial 61, [13, 103, 59], ⟨125, true, (79091/200000)⟩⟩, ⟨.polynomial 37, [20, 96, 92], ⟨349, true, (159317/500000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (159317/500000)⟩, ⟨125, true, (79091/200000)⟩, ⟨249, true, (412337/1000000)⟩, ⟨18, true, (72919/250000)⟩, ⟨45, true, (35277/100000)⟩, ⟨39, true, (410361/1000000)⟩, ⟨34, true, (405579/1000000)⟩, ⟨369, true, (94493/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨349, true, (159317/500000)⟩, ⟨125, true, (79091/200000)⟩, ⟨249, true, (412337/1000000)⟩, ⟨18, true, (72919/250000)⟩, ⟨45, true, (35277/100000)⟩, ⟨39, true, (410361/1000000)⟩, ⟨34, true, (405579/1000000)⟩, ⟨168, true, (26419/250000)⟩, ⟨157, true, (62149/500000)⟩, ⟨239, true, (15817/62500)⟩, ⟨47, true, (64603/500000)⟩, ⟨279, true, (16473/100000)⟩, ⟨246, true, (164383/1000000)⟩, ⟨256, true, (125921/1000000)⟩, ⟨69, true, (1027/8000)⟩, ⟨358, true, (100281/1000000)⟩, ⟨59, true, (111637/1000000)⟩, ⟨57, true, (32641/250000)⟩, ⟨347, true, (66317/500000)⟩, ⟨247, true, (154607/1000000)⟩, ⟨138, true, (53301/500000)⟩, ⟨56, true, (131539/1000000)⟩, ⟨15, true, (57599/500000)⟩, ⟨568, true, (179323/500000)⟩, ⟨149, true, (68573/200000)⟩, ⟨129, true, (68573/200000)⟩, ⟨235, true, (202211/500000)⟩, ⟨48, true, (398039/1000000)⟩, ⟨58, true, (705263/1000000)⟩, ⟨35, true, (705263/1000000)⟩, ⟨78, true, (939/2500)⟩, ⟨37, true, (93429/250000)⟩, ⟨237, true, (109211/500000)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 34, 35, 39, 40, 44, 46, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [58, 56, 8], ⟨145, true, (155149/500000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (344851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [53, 14, 76, 79, 24, 3, 1], ⟨156, true, (179267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [54, 15, 77, 80, 75, 28, 27], ⟨169, true, (80177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [54, 70, 18, 81, 33, 30, 65], ⟨356, true, (23733/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 71, 19, 82, 36, 37, 64], ⟨367, true, (42317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 72, 20, 83, 23, 74, 58], ⟨567, true, (6207/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 2, 28, 82, 34, 70, 64], ⟨468, true, (56329/250000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (56329/250000)⟩, ⟨567, true, (6207/62500)⟩, ⟨367, true, (42317/250000)⟩, ⟨356, true, (23733/62500)⟩, ⟨169, true, (80177/500000)⟩, ⟨156, true, (179267/1000000)⟩, ⟨134, false, (344851/500000)⟩, ⟨145, true, (155149/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 70, 25, 39, 35, 71, 65], ⟨478, true, (25081/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 1, 80, 83, 13, 37], ⟨56, true, (32953/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 2, 81, 84, 59, 75, 25], ⟨356, false, (3933/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 34, 82, 1, 89, 37, 81], ⟨236, true, (126053/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 65, 42, 29, 90, 38, 82], ⟨237, true, (226493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 71, 81, 32, 38, 37, 67], ⟨179, true, (80177/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [54, 11, 81, 27, 84, 29, 34], ⟨368, true, (767/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 70, 74, 33, 3, 27, 81], ⟨267, true, (105027/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (105027/1000000)⟩, ⟨368, true, (767/8000)⟩, ⟨179, true, (80177/500000)⟩, ⟨237, true, (226493/1000000)⟩, ⟨236, true, (126053/1000000)⟩, ⟨356, false, (3933/6250)⟩, ⟨56, true, (32953/250000)⟩, ⟨478, true, (25081/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 9, 10, 78, 45, 6], ⟨57, true, (130783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 25, 73, 75, 23, 46, 93], ⟨37, true, (377511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 26, 74, 76, 92, 8, 91], ⟨67, true, (99421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 27, 75, 77, 46, 47, 22], ⟨78, true, (383619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 28, 76, 78, 12, 43, 27], ⟨678, true, (86991/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [56, 7, 76, 77, 90, 23], ⟨247, true, (3111/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [57, 8, 77, 78, 86, 22], ⟨347, true, (132639/1000000)⟩⟩, ⟨.polynomial 42, [4, 16], ⟨35, true, (705583/1000000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (705583/1000000)⟩, ⟨347, true, (132639/1000000)⟩, ⟨247, true, (3111/20000)⟩, ⟨678, true, (86991/500000)⟩, ⟨78, true, (383619/1000000)⟩, ⟨67, true, (99421/1000000)⟩, ⟨37, true, (377511/1000000)⟩, ⟨57, true, (130783/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [5, 17], ⟨58, true, (705583/1000000)⟩⟩, ⟨.polynomial 62, [102, 6, 9], ⟨27, true, (37181/125000)⟩⟩, ⟨.polynomial 46, [36, 9, 84], ⟨45, true, (352989/1000000)⟩⟩, ⟨.polynomial 47, [101, 98, 19], ⟨48, true, (102829/250000)⟩⟩, ⟨.polynomial 63, [15, 96, 90], ⟨235, true, (412493/1000000)⟩⟩, ⟨.polynomial 48, [17, 96, 89], ⟨123, true, (312053/1000000)⟩⟩, ⟨.polynomial 49, [8, 41, 85], ⟨249, true, (2583/6250)⟩⟩, ⟨.polynomial 51, [98, 97, 27], ⟨129, true, (173177/500000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (173177/500000)⟩, ⟨249, true, (2583/6250)⟩, ⟨123, true, (312053/1000000)⟩, ⟨235, true, (412493/1000000)⟩, ⟨48, true, (102829/250000)⟩, ⟨45, true, (352989/1000000)⟩, ⟨27, true, (37181/125000)⟩, ⟨58, true, (705583/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨129, true, (173177/500000)⟩, ⟨249, true, (2583/6250)⟩, ⟨123, true, (312053/1000000)⟩, ⟨235, true, (412493/1000000)⟩, ⟨48, true, (102829/250000)⟩, ⟨45, true, (352989/1000000)⟩, ⟨27, true, (37181/125000)⟩, ⟨58, true, (705583/1000000)⟩, ⟨35, true, (705583/1000000)⟩, ⟨347, true, (132639/1000000)⟩, ⟨678, true, (86991/500000)⟩, ⟨78, true, (383619/1000000)⟩, ⟨37, true, (377511/1000000)⟩, ⟨368, true, (767/8000)⟩, ⟨179, true, (80177/500000)⟩, ⟨237, true, (226493/1000000)⟩, ⟨236, true, (126053/1000000)⟩, ⟨356, false, (3933/6250)⟩, ⟨478, true, (25081/200000)⟩, ⟨567, true, (6207/62500)⟩, ⟨356, true, (23733/62500)⟩, ⟨156, true, (179267/1000000)⟩, ⟨134, false, (344851/500000)⟩, ⟨18, true, (72919/250000)⟩, ⟨39, true, (410361/1000000)⟩, ⟨239, true, (15817/62500)⟩, ⟨358, true, (100281/1000000)⟩, ⟨59, true, (111637/1000000)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 23, 25, 27, 29, 30, 35, 37, 41, 47, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [9, 54, 50], ⟨349, true, (318639/1000000)⟩⟩, ⟨.polynomial 53, [52, 51, 15], ⟨149, true, (173177/500000)⟩⟩, ⟨.polynomial 55, [21, 50, 12], ⟨568, true, (183147/500000)⟩⟩, ⟨.polynomial 0, [11, 70, 74, 30, 46], ⟨15, true, (11543/100000)⟩⟩, ⟨.polynomial 1, [9, 70, 73, 11, 46], ⟨56, true, (131879/1000000)⟩⟩, ⟨.polynomial 3, [78, 31, 13, 70, 44], ⟨38, true, (99749/1000000)⟩⟩, ⟨.polynomial 4, [8, 64, 71, 65, 46], ⟨138, true, (106663/1000000)⟩⟩, ⟨.polynomial 5, [71, 57, 8, 58, 37], ⟨247, true, (38929/250000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (38929/250000)⟩, ⟨138, true, (106663/1000000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨56, true, (131879/1000000)⟩, ⟨15, true, (11543/100000)⟩, ⟨568, true, (183147/500000)⟩, ⟨149, true, (173177/500000)⟩, ⟨349, true, (318639/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [67, 58, 7, 59, 38], ⟨347, true, (829/6250)⟩⟩, ⟨.polynomial 8, [17, 58, 5, 65, 42], ⟨59, true, (22349/200000)⟩⟩, ⟨.polynomial 67, [18, 29, 5, 67, 27], ⟨57, true, (32711/250000)⟩⟩, ⟨.polynomial 11, [13, 9, 11, 70, 48], ⟨139, true, (37197/125000)⟩⟩, ⟨.polynomial 12, [6, 64, 19, 70, 54], ⟨358, true, (10033/100000)⟩⟩, ⟨.polynomial 13, [38, 62, 13, 69, 45], ⟨259, true, (174157/1000000)⟩⟩, ⟨.polynomial 57, [12, 84, 2, 83, 13, 82, 36], ⟨69, true, (129793/1000000)⟩⟩, ⟨.polynomial 18, [23, 76, 71, 87, 5, 31, 58], ⟨256, true, (12603/100000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (12603/100000)⟩, ⟨69, true, (129793/1000000)⟩, ⟨259, true, (174157/1000000)⟩, ⟨358, true, (10033/100000)⟩, ⟨139, true, (37197/125000)⟩, ⟨57, true, (32711/250000)⟩, ⟨59, true, (22349/200000)⟩, ⟨347, true, (829/6250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [75, 77, 14, 32, 15, 78, 48], ⟨246, true, (82619/500000)⟩⟩, ⟨.polynomial 64, [73, 23, 7, 32, 41, 80, 61], ⟨279, true, (20913/125000)⟩⟩, ⟨.polynomial 65, [23, 31, 70, 88, 22, 38, 59], ⟨346, true, (45349/200000)⟩⟩, ⟨.polynomial 68, [68, 35, 19, 39, 5, 74, 54], ⟨369, true, (47961/250000)⟩⟩, ⟨.polynomial 26, [16, 38, 43, 73, 27, 71, 49], ⟨47, true, (1039/8000)⟩⟩, ⟨.polynomial 66, [23, 68, 9, 84, 21, 78, 49], ⟨239, true, (254961/1000000)⟩⟩, ⟨.polynomial 27, [86, 69, 20, 85, 22, 75, 58], ⟨157, true, (25009/200000)⟩⟩, ⟨.polynomial 58, [10, 91, 30, 78, 17, 44, 67], ⟨168, true, (53021/500000)⟩⟩]
def state28 : List Endpoint := [⟨168, true, (53021/500000)⟩, ⟨157, true, (25009/200000)⟩, ⟨239, true, (254961/1000000)⟩, ⟨47, true, (1039/8000)⟩, ⟨369, true, (47961/250000)⟩, ⟨346, true, (45349/200000)⟩, ⟨279, true, (20913/125000)⟩, ⟨246, true, (82619/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [94, 93, 5], ⟨34, true, (82549/200000)⟩⟩, ⟨.polynomial 60, [95, 10, 5], ⟨39, true, (414637/1000000)⟩⟩, ⟨.polynomial 31, [5, 15, 79], ⟨45, true, (353719/1000000)⟩⟩, ⟨.polynomial 33, [95, 93, 3], ⟨18, true, (146021/500000)⟩⟩, ⟨.polynomial 35, [20, 10, 78], ⟨249, true, (20801/50000)⟩⟩, ⟨.polynomial 61, [13, 91, 50], ⟨125, true, (398297/1000000)⟩⟩, ⟨.polynomial 37, [21, 84, 80], ⟨349, true, (3983/12500)⟩⟩, ⟨.polynomial 38, [84, 82, 8], ⟨145, true, (62209/200000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (62209/200000)⟩, ⟨349, true, (3983/12500)⟩, ⟨125, true, (398297/1000000)⟩, ⟨249, true, (20801/50000)⟩, ⟨18, true, (146021/500000)⟩, ⟨45, true, (353719/1000000)⟩, ⟨39, true, (414637/1000000)⟩, ⟨34, true, (82549/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [0], ⟨134, false, (137791/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [79, 16, 102, 105, 29, 3, 1], ⟨156, true, (179921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [80, 17, 103, 106, 101, 34, 32], ⟨169, true, (32259/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 96, 20, 107, 43, 38, 91], ⟨356, true, (95499/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 97, 21, 108, 48, 51, 90], ⟨367, true, (4303/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 98, 22, 109, 26, 100, 84], ⟨567, true, (99359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 2, 33, 108, 42, 96, 90], ⟨468, true, (231899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 96, 28, 51, 43, 97, 91], ⟨478, true, (3963/31250)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (3963/31250)⟩, ⟨468, true, (231899/1000000)⟩, ⟨567, true, (99359/1000000)⟩, ⟨367, true, (4303/25000)⟩, ⟨356, true, (95499/250000)⟩, ⟨169, true, (32259/200000)⟩, ⟨156, true, (179921/1000000)⟩, ⟨134, false, (137791/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨478, true, (3963/31250)⟩, ⟨468, true, (231899/1000000)⟩, ⟨567, true, (99359/1000000)⟩, ⟨367, true, (4303/25000)⟩, ⟨356, true, (95499/250000)⟩, ⟨169, true, (32259/200000)⟩, ⟨156, true, (179921/1000000)⟩, ⟨134, false, (137791/200000)⟩, ⟨349, true, (3983/12500)⟩, ⟨249, true, (20801/50000)⟩, ⟨18, true, (146021/500000)⟩, ⟨45, true, (353719/1000000)⟩, ⟨39, true, (414637/1000000)⟩, ⟨34, true, (82549/200000)⟩, ⟨168, true, (53021/500000)⟩, ⟨157, true, (25009/200000)⟩, ⟨239, true, (254961/1000000)⟩, ⟨47, true, (1039/8000)⟩, ⟨279, true, (20913/125000)⟩, ⟨246, true, (82619/500000)⟩, ⟨256, true, (12603/100000)⟩, ⟨69, true, (129793/1000000)⟩, ⟨358, true, (10033/100000)⟩, ⟨57, true, (32711/250000)⟩, ⟨59, true, (22349/200000)⟩, ⟨347, true, (829/6250)⟩, ⟨247, true, (38929/250000)⟩, ⟨138, true, (106663/1000000)⟩, ⟨568, true, (183147/500000)⟩, ⟨149, true, (173177/500000)⟩, ⟨129, true, (173177/500000)⟩, ⟨235, true, (412493/1000000)⟩, ⟨48, true, (102829/250000)⟩, ⟨58, true, (705583/1000000)⟩, ⟨35, true, (705583/1000000)⟩, ⟨78, true, (383619/1000000)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 37, 38, 40, 43, 44, 47, 48, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [50, 1, 74, 77, 11, 33], ⟨56, true, (13197/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [51, 2, 75, 78, 53, 69, 23], ⟨356, false, (314637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 30, 76, 1, 83, 33, 75], ⟨236, true, (12691/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 59, 38, 26, 84, 34, 76], ⟨237, true, (58219/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [50, 65, 75, 30, 34, 33, 61], ⟨179, true, (32259/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [48, 11, 75, 25, 78, 27, 32], ⟨368, true, (23973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [48, 64, 68, 31, 3, 25, 75], ⟨267, true, (4209/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 9, 10, 72, 41, 6], ⟨57, true, (130911/1000000)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (130911/1000000)⟩, ⟨267, true, (4209/40000)⟩, ⟨368, true, (23973/250000)⟩, ⟨179, true, (32259/200000)⟩, ⟨237, true, (58219/250000)⟩, ⟨236, true, (12691/100000)⟩, ⟨356, false, (314637/500000)⟩, ⟨56, true, (13197/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 23, 67, 69, 21, 42, 87], ⟨37, true, (189663/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 24, 68, 70, 41, 42, 19], ⟨78, true, (386991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [49, 25, 69, 71, 11, 38, 24], ⟨678, true, (35419/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 6, 69, 70, 88, 87, 32], ⟨67, true, (1989/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [50, 7, 70, 71, 84, 21], ⟨247, true, (39049/250000)⟩⟩, ⟨.polynomial 42, [1, 15], ⟨35, true, (705659/1000000)⟩⟩, ⟨.polynomial 43, [2, 16], ⟨58, true, (705659/1000000)⟩⟩, ⟨.polynomial 62, [95, 3, 8], ⟨27, true, (11907/40000)⟩⟩]
def state32 : List Endpoint := [⟨27, true, (11907/40000)⟩, ⟨58, true, (705659/1000000)⟩, ⟨35, true, (705659/1000000)⟩, ⟨247, true, (39049/250000)⟩, ⟨67, true, (1989/20000)⟩, ⟨678, true, (35419/200000)⟩, ⟨78, true, (386991/1000000)⟩, ⟨37, true, (189663/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [33, 8, 77], ⟨45, true, (176893/500000)⟩⟩, ⟨.polynomial 47, [94, 91, 18], ⟨48, true, (417899/1000000)⟩⟩, ⟨.polynomial 63, [14, 89, 83], ⟨235, true, (104719/250000)⟩⟩, ⟨.polynomial 48, [16, 89, 82], ⟨123, true, (31291/100000)⟩⟩, ⟨.polynomial 49, [7, 38, 78], ⟨249, true, (833/2000)⟩⟩, ⟨.polynomial 51, [91, 90, 26], ⟨129, true, (69459/200000)⟩⟩, ⟨.polynomial 53, [81, 80, 17], ⟨149, true, (69459/200000)⟩⟩, ⟨.polynomial 55, [25, 79, 12], ⟨568, true, (184727/500000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (184727/500000)⟩, ⟨149, true, (69459/200000)⟩, ⟨129, true, (69459/200000)⟩, ⟨249, true, (833/2000)⟩, ⟨123, true, (31291/100000)⟩, ⟨235, true, (104719/250000)⟩, ⟨48, true, (417899/1000000)⟩, ⟨45, true, (176893/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [10, 99, 103, 48, 75], ⟨15, true, (57737/500000)⟩⟩, ⟨.polynomial 1, [8, 99, 102, 10, 75], ⟨56, true, (32997/250000)⟩⟩, ⟨.polynomial 3, [107, 48, 12, 99, 73], ⟨38, true, (19953/200000)⟩⟩, ⟨.polynomial 4, [7, 93, 100, 94, 75], ⟨138, true, (21357/200000)⟩⟩, ⟨.polynomial 5, [100, 86, 7, 87, 66], ⟨247, true, (3907/25000)⟩⟩, ⟨.polynomial 8, [15, 86, 4, 93, 70], ⟨59, true, (111767/1000000)⟩⟩, ⟨.polynomial 67, [16, 32, 4, 95, 28], ⟨57, true, (65463/500000)⟩⟩, ⟨.polynomial 11, [11, 8, 9, 98, 76], ⟨139, true, (149363/500000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (149363/500000)⟩, ⟨57, true, (65463/500000)⟩, ⟨59, true, (111767/1000000)⟩, ⟨247, true, (3907/25000)⟩, ⟨138, true, (21357/200000)⟩, ⟨38, true, (19953/200000)⟩, ⟨56, true, (32997/250000)⟩, ⟨15, true, (57737/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨139, true, (149363/500000)⟩, ⟨57, true, (65463/500000)⟩, ⟨59, true, (111767/1000000)⟩, ⟨247, true, (3907/25000)⟩, ⟨138, true, (21357/200000)⟩, ⟨38, true, (19953/200000)⟩, ⟨56, true, (32997/250000)⟩, ⟨15, true, (57737/500000)⟩, ⟨568, true, (184727/500000)⟩, ⟨149, true, (69459/200000)⟩, ⟨129, true, (69459/200000)⟩, ⟨123, true, (31291/100000)⟩, ⟨235, true, (104719/250000)⟩, ⟨48, true, (417899/1000000)⟩, ⟨45, true, (176893/500000)⟩, ⟨27, true, (11907/40000)⟩, ⟨58, true, (705659/1000000)⟩, ⟨35, true, (705659/1000000)⟩, ⟨78, true, (386991/1000000)⟩, ⟨37, true, (189663/500000)⟩, ⟨368, true, (23973/250000)⟩, ⟨237, true, (58219/250000)⟩, ⟨236, true, (12691/100000)⟩, ⟨478, true, (3963/31250)⟩, ⟨356, true, (95499/250000)⟩, ⟨156, true, (179921/1000000)⟩, ⟨134, false, (137791/200000)⟩, ⟨349, true, (3983/12500)⟩, ⟨18, true, (146021/500000)⟩, ⟨39, true, (414637/1000000)⟩, ⟨239, true, (254961/1000000)⟩, ⟨347, true, (829/6250)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 28, 29, 32, 36, 38, 39, 40, 42, 44, 48, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 12, [5, 56, 16, 62, 46], ⟨358, true, (50171/500000)⟩⟩, ⟨.polynomial 13, [31, 54, 11, 61, 37], ⟨259, true, (21849/125000)⟩⟩, ⟨.polynomial 57, [11, 76, 2, 75, 29, 74, 28], ⟨69, true, (16277/125000)⟩⟩, ⟨.polynomial 18, [20, 68, 63, 79, 5, 25, 50], ⟨256, true, (31539/250000)⟩⟩, ⟨.polynomial 19, [67, 69, 13, 26, 31, 70, 40], ⟨246, true, (165841/1000000)⟩⟩, ⟨.polynomial 64, [65, 20, 7, 26, 34, 72, 53], ⟨279, true, (168651/1000000)⟩⟩, ⟨.polynomial 65, [20, 26, 62, 80, 19, 30, 51], ⟨346, true, (115387/500000)⟩⟩, ⟨.polynomial 68, [60, 29, 17, 31, 5, 66, 46], ⟨369, true, (48347/250000)⟩⟩]
def state35 : List Endpoint := [⟨369, true, (48347/250000)⟩, ⟨346, true, (115387/500000)⟩, ⟨279, true, (168651/1000000)⟩, ⟨246, true, (165841/1000000)⟩, ⟨256, true, (31539/250000)⟩, ⟨69, true, (16277/125000)⟩, ⟨259, true, (21849/125000)⟩, ⟨358, true, (50171/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [15, 31, 36, 65, 24, 63, 41], ⟨47, true, (130129/1000000)⟩⟩, ⟨.polynomial 66, [20, 60, 9, 76, 19, 70, 41], ⟨239, true, (255747/1000000)⟩⟩, ⟨.polynomial 27, [78, 61, 19, 77, 20, 67, 50], ⟨157, true, (125247/1000000)⟩⟩, ⟨.polynomial 58, [10, 83, 27, 70, 16, 36, 59], ⟨168, true, (106129/1000000)⟩⟩, ⟨.polynomial 29, [86, 85, 5], ⟨34, true, (208387/500000)⟩⟩, ⟨.polynomial 60, [87, 10, 5], ⟨39, true, (104151/250000)⟩⟩, ⟨.polynomial 31, [5, 15, 71], ⟨45, true, (70811/200000)⟩⟩, ⟨.polynomial 33, [87, 85, 3], ⟨18, true, (292129/1000000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (292129/1000000)⟩, ⟨45, true, (70811/200000)⟩, ⟨39, true, (104151/250000)⟩, ⟨34, true, (208387/500000)⟩, ⟨168, true, (106129/1000000)⟩, ⟨157, true, (125247/1000000)⟩, ⟨239, true, (255747/1000000)⟩, ⟨47, true, (130129/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [19, 10, 70], ⟨249, true, (417931/1000000)⟩⟩, ⟨.polynomial 61, [13, 83, 42], ⟨125, true, (399077/1000000)⟩⟩, ⟨.polynomial 38, [75, 73, 7], ⟨145, true, (311247/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (688753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [70, 15, 93, 96, 27, 2, 1], ⟨156, true, (36017/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [71, 16, 94, 97, 92, 31, 30], ⟨169, true, (161549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 87, 19, 98, 39, 34, 82], ⟨356, true, (95903/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 88, 20, 99, 42, 44, 81], ⟨367, true, (174029/1000000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (174029/1000000)⟩, ⟨356, true, (95903/250000)⟩, ⟨169, true, (161549/1000000)⟩, ⟨156, true, (36017/200000)⟩, ⟨134, false, (688753/1000000)⟩, ⟨145, true, (311247/1000000)⟩, ⟨125, true, (399077/1000000)⟩, ⟨249, true, (417931/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 89, 21, 100, 25, 91, 75], ⟨567, true, (99373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 2, 31, 99, 38, 87, 81], ⟨468, true, (58843/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 87, 27, 45, 39, 88, 82], ⟨478, true, (25503/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [73, 1, 97, 100, 12, 43], ⟨56, true, (66011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [74, 2, 98, 101, 76, 92, 27], ⟨356, false, (629273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 37, 99, 1, 106, 41, 98], ⟨236, true, (127587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 82, 48, 31, 107, 42, 99], ⟨237, true, (9477/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [73, 88, 98, 34, 41, 40, 84], ⟨179, true, (161549/1000000)⟩⟩]
def state38 : List Endpoint := [⟨179, true, (161549/1000000)⟩, ⟨237, true, (9477/40000)⟩, ⟨236, true, (127587/1000000)⟩, ⟨356, false, (629273/1000000)⟩, ⟨56, true, (66011/500000)⟩, ⟨478, true, (25503/200000)⟩, ⟨468, true, (58843/250000)⟩, ⟨567, true, (99373/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [71, 11, 98, 28, 101, 31, 36], ⟨368, true, (47957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [71, 87, 91, 64, 3, 28, 98], ⟨267, true, (26343/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 9, 10, 95, 51, 6], ⟨57, true, (130947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 24, 90, 92, 22, 52, 110], ⟨37, true, (95071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [71, 25, 91, 93, 49, 52, 20], ⟨78, true, (388567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 26, 92, 94, 11, 45, 25], ⟨678, true, (17849/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [72, 6, 92, 93, 111, 110, 35], ⟨67, true, (3981/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 7, 93, 94, 107, 22], ⟨247, true, (156531/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (156531/1000000)⟩, ⟨67, true, (3981/40000)⟩, ⟨678, true, (17849/100000)⟩, ⟨78, true, (388567/1000000)⟩, ⟨37, true, (95071/250000)⟩, ⟨57, true, (130947/1000000)⟩, ⟨267, true, (26343/250000)⟩, ⟨368, true, (47957/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨247, true, (156531/1000000)⟩, ⟨67, true, (3981/40000)⟩, ⟨678, true, (17849/100000)⟩, ⟨78, true, (388567/1000000)⟩, ⟨37, true, (95071/250000)⟩, ⟨57, true, (130947/1000000)⟩, ⟨267, true, (26343/250000)⟩, ⟨368, true, (47957/500000)⟩, ⟨179, true, (161549/1000000)⟩, ⟨237, true, (9477/40000)⟩, ⟨236, true, (127587/1000000)⟩, ⟨356, false, (629273/1000000)⟩, ⟨478, true, (25503/200000)⟩, ⟨468, true, (58843/250000)⟩, ⟨567, true, (99373/1000000)⟩, ⟨356, true, (95903/250000)⟩, ⟨169, true, (161549/1000000)⟩, ⟨156, true, (36017/200000)⟩, ⟨134, false, (688753/1000000)⟩, ⟨18, true, (292129/1000000)⟩, ⟨39, true, (104151/250000)⟩, ⟨239, true, (255747/1000000)⟩, ⟨47, true, (130129/1000000)⟩, ⟨279, true, (168651/1000000)⟩, ⟨358, true, (50171/500000)⟩, ⟨59, true, (111767/1000000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 26, 30, 31, 34, 39, 42, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [1, 14], ⟨35, true, (176437/250000)⟩⟩, ⟨.polynomial 43, [2, 15], ⟨58, true, (176437/250000)⟩⟩, ⟨.polynomial 62, [74, 3, 8], ⟨27, true, (297897/1000000)⟩⟩, ⟨.polynomial 46, [25, 8, 56], ⟨45, true, (88519/250000)⟩⟩, ⟨.polynomial 47, [73, 70, 17], ⟨48, true, (105343/250000)⟩⟩, ⟨.polynomial 63, [14, 68, 62], ⟨235, true, (16917/40000)⟩⟩, ⟨.polynomial 48, [16, 68, 61], ⟨123, true, (313587/1000000)⟩⟩, ⟨.polynomial 49, [7, 30, 57], ⟨249, true, (209091/500000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (209091/500000)⟩, ⟨123, true, (313587/1000000)⟩, ⟨235, true, (16917/40000)⟩, ⟨48, true, (105343/250000)⟩, ⟨45, true, (88519/250000)⟩, ⟨27, true, (297897/1000000)⟩, ⟨58, true, (176437/250000)⟩, ⟨35, true, (176437/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [70, 69, 24], ⟨129, true, (347549/1000000)⟩⟩, ⟨.polynomial 53, [60, 59, 17], ⟨149, true, (347549/1000000)⟩⟩, ⟨.polynomial 55, [24, 58, 12], ⟨568, true, (370863/1000000)⟩⟩, ⟨.polynomial 0, [10, 78, 82, 36, 54], ⟨15, true, (115491/1000000)⟩⟩, ⟨.polynomial 1, [8, 78, 81, 10, 54], ⟨56, true, (26407/200000)⟩⟩, ⟨.polynomial 3, [86, 37, 12, 78, 52], ⟨38, true, (99777/1000000)⟩⟩, ⟨.polynomial 4, [7, 72, 79, 73, 54], ⟨138, true, (106881/1000000)⟩⟩, ⟨.polynomial 5, [79, 65, 7, 66, 45], ⟨247, true, (6263/40000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (6263/40000)⟩, ⟨138, true, (106881/1000000)⟩, ⟨38, true, (99777/1000000)⟩, ⟨56, true, (26407/200000)⟩, ⟨15, true, (115491/1000000)⟩, ⟨568, true, (370863/1000000)⟩, ⟨149, true, (347549/1000000)⟩, ⟨129, true, (347549/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 8, [15, 65, 4, 72, 49], ⟨59, true, (55891/500000)⟩⟩, ⟨.polynomial 67, [16, 31, 4, 74, 28], ⟨57, true, (130963/1000000)⟩⟩, ⟨.polynomial 11, [11, 8, 9, 77, 55], ⟨139, true, (149607/500000)⟩⟩, ⟨.polynomial 12, [5, 71, 17, 77, 61], ⟨358, true, (50177/500000)⟩⟩, ⟨.polynomial 13, [41, 69, 11, 76, 52], ⟨259, true, (7/40)⟩⟩, ⟨.polynomial 57, [11, 91, 2, 90, 47, 89, 39], ⟨69, true, (26071/200000)⟩⟩, ⟨.polynomial 18, [21, 83, 78, 94, 5, 32, 65], ⟨256, true, (63129/500000)⟩⟩, ⟨.polynomial 19, [82, 84, 13, 33, 49, 85, 55], ⟨246, true, (166229/1000000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (166229/1000000)⟩, ⟨256, true, (63129/500000)⟩, ⟨69, true, (26071/200000)⟩, ⟨259, true, (7/40)⟩, ⟨358, true, (50177/500000)⟩, ⟨139, true, (149607/500000)⟩, ⟨57, true, (130963/1000000)⟩, ⟨59, true, (55891/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [80, 21, 7, 33, 44, 87, 68], ⟨279, true, (42363/250000)⟩⟩, ⟨.polynomial 65, [21, 32, 77, 95, 20, 40, 66], ⟨346, true, (46621/200000)⟩⟩, ⟨.polynomial 68, [75, 36, 17, 41, 5, 81, 61], ⟨369, true, (4857/25000)⟩⟩, ⟨.polynomial 26, [15, 39, 46, 80, 25, 78, 56], ⟨47, true, (130249/1000000)⟩⟩, ⟨.polynomial 66, [21, 75, 9, 91, 19, 85, 56], ⟨239, true, (128063/500000)⟩⟩, ⟨.polynomial 27, [93, 76, 19, 92, 20, 82, 65], ⟨157, true, (125301/1000000)⟩⟩, ⟨.polynomial 58, [10, 98, 28, 85, 16, 47, 74], ⟨168, true, (106161/1000000)⟩⟩, ⟨.polynomial 29, [101, 100, 5], ⟨34, true, (83821/200000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (83821/200000)⟩, ⟨168, true, (106161/1000000)⟩, ⟨157, true, (125301/1000000)⟩, ⟨239, true, (128063/500000)⟩, ⟨47, true, (130249/1000000)⟩, ⟨369, true, (4857/25000)⟩, ⟨346, true, (46621/200000)⟩, ⟨279, true, (42363/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 60, [102, 10, 5], ⟨39, true, (83527/200000)⟩⟩, ⟨.polynomial 31, [5, 15, 86], ⟨45, true, (88553/250000)⟩⟩, ⟨.polynomial 33, [102, 100, 3], ⟨18, true, (292161/1000000)⟩⟩, ⟨.polynomial 35, [19, 10, 85], ⟨249, true, (419027/1000000)⟩⟩, ⟨.polynomial 61, [13, 98, 53], ⟨125, true, (399343/1000000)⟩⟩, ⟨.polynomial 38, [90, 88, 7], ⟨145, true, (311301/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (688699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [85, 15, 108, 111, 27, 2, 1], ⟨156, true, (180141/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (180141/1000000)⟩, ⟨134, false, (688699/1000000)⟩, ⟨145, true, (311301/1000000)⟩, ⟨125, true, (399343/1000000)⟩, ⟨249, true, (419027/1000000)⟩, ⟨18, true, (292161/1000000)⟩, ⟨45, true, (88553/250000)⟩, ⟨39, true, (83527/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨156, true, (180141/1000000)⟩, ⟨134, false, (688699/1000000)⟩, ⟨249, true, (419027/1000000)⟩, ⟨18, true, (292161/1000000)⟩, ⟨45, true, (88553/250000)⟩, ⟨39, true, (83527/200000)⟩, ⟨34, true, (83821/200000)⟩, ⟨168, true, (106161/1000000)⟩, ⟨157, true, (125301/1000000)⟩, ⟨239, true, (128063/500000)⟩, ⟨47, true, (130249/1000000)⟩, ⟨279, true, (42363/250000)⟩, ⟨246, true, (166229/1000000)⟩, ⟨256, true, (63129/500000)⟩, ⟨69, true, (26071/200000)⟩, ⟨358, true, (50177/500000)⟩, ⟨57, true, (130963/1000000)⟩, ⟨59, true, (55891/500000)⟩, ⟨247, true, (6263/40000)⟩, ⟨138, true, (106881/1000000)⟩, ⟨56, true, (26407/200000)⟩, ⟨568, true, (370863/1000000)⟩, ⟨149, true, (347549/1000000)⟩, ⟨129, true, (347549/1000000)⟩, ⟨235, true, (16917/40000)⟩, ⟨48, true, (105343/250000)⟩, ⟨58, true, (176437/250000)⟩, ⟨35, true, (176437/250000)⟩, ⟨78, true, (388567/1000000)⟩, ⟨37, true, (95071/250000)⟩, ⟨237, true, (9477/40000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 29, 30, 31, 34, 35, 38, 39, 43, 44, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [50, 12, 73, 76, 71, 23, 22], ⟨169, true, (161617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 66, 15, 77, 28, 25, 61], ⟨356, true, (48077/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [51, 67, 16, 78, 31, 32, 60], ⟨367, true, (175179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [52, 68, 17, 79, 19, 70, 54], ⟨567, true, (99379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 2, 24, 78, 29, 66, 60], ⟨468, true, (23727/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 66, 21, 34, 30, 67, 61], ⟨478, true, (31971/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [52, 1, 76, 79, 10, 32], ⟨56, true, (33013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [53, 2, 77, 80, 55, 71, 22], ⟨356, false, (629271/1000000)⟩⟩]
def state45 : List Endpoint := [⟨356, false, (629271/1000000)⟩, ⟨56, true, (33013/250000)⟩, ⟨478, true, (31971/250000)⟩, ⟨468, true, (23727/100000)⟩, ⟨567, true, (99379/1000000)⟩, ⟨367, true, (175179/1000000)⟩, ⟨356, true, (48077/125000)⟩, ⟨169, true, (161617/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 29, 78, 1, 85, 32, 77], ⟨236, true, (128017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 61, 37, 25, 86, 33, 78], ⟨237, true, (239307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [53, 67, 77, 28, 33, 32, 63], ⟨179, true, (161617/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [51, 11, 77, 24, 80, 26, 30], ⟨368, true, (95931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 66, 70, 44, 3, 24, 77], ⟨267, true, (52733/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 9, 10, 74, 40, 6], ⟨57, true, (32743/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 22, 69, 71, 20, 41, 89], ⟨37, true, (11901/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [51, 23, 70, 72, 40, 41, 18], ⟨78, true, (389387/1000000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (389387/1000000)⟩, ⟨37, true, (11901/31250)⟩, ⟨57, true, (32743/250000)⟩, ⟨267, true, (52733/500000)⟩, ⟨368, true, (95931/1000000)⟩, ⟨179, true, (161617/1000000)⟩, ⟨237, true, (239307/1000000)⟩, ⟨236, true, (128017/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 24, 71, 73, 11, 37, 23], ⟨678, true, (89589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 6, 71, 72, 90, 89, 31], ⟨67, true, (99549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [53, 7, 72, 73, 86, 20], ⟨247, true, (156723/1000000)⟩⟩, ⟨.polynomial 42, [1, 15], ⟨35, true, (352889/500000)⟩⟩, ⟨.polynomial 43, [2, 16], ⟨58, true, (352889/500000)⟩⟩, ⟨.polynomial 62, [97, 3, 8], ⟨27, true, (59603/200000)⟩⟩, ⟨.polynomial 46, [32, 8, 79], ⟨45, true, (354221/1000000)⟩⟩, ⟨.polynomial 47, [96, 93, 18], ⟨48, true, (42327/100000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (42327/100000)⟩, ⟨45, true, (354221/1000000)⟩, ⟨27, true, (59603/200000)⟩, ⟨58, true, (352889/500000)⟩, ⟨35, true, (352889/500000)⟩, ⟨247, true, (156723/1000000)⟩, ⟨67, true, (99549/1000000)⟩, ⟨678, true, (89589/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [14, 91, 85], ⟨235, true, (425307/1000000)⟩⟩, ⟨.polynomial 48, [16, 91, 84], ⟨123, true, (314017/1000000)⟩⟩, ⟨.polynomial 49, [7, 37, 80], ⟨249, true, (16767/40000)⟩⟩, ⟨.polynomial 51, [93, 92, 26], ⟨129, true, (347617/1000000)⟩⟩, ⟨.polynomial 53, [83, 82, 17], ⟨149, true, (347617/1000000)⟩⟩, ⟨.polynomial 55, [25, 81, 12], ⟨568, true, (371557/1000000)⟩⟩, ⟨.polynomial 0, [10, 101, 105, 47, 77], ⟨15, true, (231/2000)⟩⟩, ⟨.polynomial 1, [8, 101, 104, 10, 77], ⟨56, true, (132057/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (132057/1000000)⟩, ⟨15, true, (231/2000)⟩, ⟨568, true, (371557/1000000)⟩, ⟨149, true, (347617/1000000)⟩, ⟨129, true, (347617/1000000)⟩, ⟨249, true, (16767/40000)⟩, ⟨123, true, (314017/1000000)⟩, ⟨235, true, (425307/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨56, true, (132057/1000000)⟩, ⟨15, true, (231/2000)⟩, ⟨568, true, (371557/1000000)⟩, ⟨149, true, (347617/1000000)⟩, ⟨129, true, (347617/1000000)⟩, ⟨249, true, (16767/40000)⟩, ⟨123, true, (314017/1000000)⟩, ⟨235, true, (425307/1000000)⟩, ⟨48, true, (42327/100000)⟩, ⟨45, true, (354221/1000000)⟩, ⟨27, true, (59603/200000)⟩, ⟨58, true, (352889/500000)⟩, ⟨35, true, (352889/500000)⟩, ⟨78, true, (389387/1000000)⟩, ⟨37, true, (11901/31250)⟩, ⟨368, true, (95931/1000000)⟩, ⟨237, true, (239307/1000000)⟩, ⟨236, true, (128017/1000000)⟩, ⟨356, false, (629271/1000000)⟩, ⟨478, true, (31971/250000)⟩, ⟨567, true, (99379/1000000)⟩, ⟨356, true, (48077/125000)⟩, ⟨156, true, (180141/1000000)⟩, ⟨134, false, (688699/1000000)⟩, ⟨18, true, (292161/1000000)⟩, ⟨39, true, (83527/200000)⟩, ⟨239, true, (128063/500000)⟩, ⟨358, true, (50177/500000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 22, 23, 24, 26, 28, 30, 32, 33, 35, 37, 41, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [74, 27, 12, 66, 41], ⟨38, true, (49891/500000)⟩⟩, ⟨.polynomial 5, [66, 52, 6, 53, 33], ⟨247, true, (156749/1000000)⟩⟩, ⟨.polynomial 8, [14, 52, 3, 59, 37], ⟨59, true, (27947/250000)⟩⟩, ⟨.polynomial 67, [15, 23, 3, 61, 21], ⟨57, true, (65489/500000)⟩⟩, ⟨.polynomial 11, [10, 7, 8, 64, 43], ⟨139, true, (74861/250000)⟩⟩, ⟨.polynomial 12, [4, 58, 16, 64, 48], ⟨358, true, (50179/500000)⟩⟩, ⟨.polynomial 13, [32, 56, 10, 63, 40], ⟨259, true, (175079/1000000)⟩⟩, ⟨.polynomial 57, [10, 78, 2, 77, 35, 76, 30], ⟨69, true, (26081/200000)⟩⟩]
def state49 : List Endpoint := [⟨69, true, (26081/200000)⟩, ⟨259, true, (175079/1000000)⟩, ⟨358, true, (50179/500000)⟩, ⟨139, true, (74861/250000)⟩, ⟨57, true, (65489/500000)⟩, ⟨59, true, (27947/250000)⟩, ⟨247, true, (156749/1000000)⟩, ⟨38, true, (49891/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [20, 70, 65, 81, 5, 25, 52], ⟨256, true, (1579/12500)⟩⟩, ⟨.polynomial 19, [69, 71, 12, 26, 37, 72, 43], ⟨246, true, (83229/500000)⟩⟩, ⟨.polynomial 64, [67, 20, 7, 26, 35, 74, 55], ⟨279, true, (10619/62500)⟩⟩, ⟨.polynomial 65, [20, 26, 64, 82, 19, 32, 53], ⟨346, true, (58611/250000)⟩⟩, ⟨.polynomial 68, [62, 29, 16, 33, 5, 68, 49], ⟨369, true, (48697/250000)⟩⟩, ⟨.polynomial 26, [14, 32, 37, 67, 24, 65, 44], ⟨47, true, (130309/1000000)⟩⟩, ⟨.polynomial 27, [79, 62, 17, 78, 18, 68, 52], ⟨157, true, (31329/250000)⟩⟩, ⟨.polynomial 58, [9, 84, 26, 71, 14, 37, 60], ⟨168, true, (26543/250000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (26543/250000)⟩, ⟨157, true, (31329/250000)⟩, ⟨47, true, (130309/1000000)⟩, ⟨369, true, (48697/250000)⟩, ⟨346, true, (58611/250000)⟩, ⟨279, true, (10619/62500)⟩, ⟨246, true, (83229/500000)⟩, ⟨256, true, (1579/12500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [87, 86, 4], ⟨34, true, (105111/250000)⟩⟩, ⟨.polynomial 60, [88, 9, 4], ⟨39, true, (418193/1000000)⟩⟩, ⟨.polynomial 31, [4, 14, 72], ⟨45, true, (354287/1000000)⟩⟩, ⟨.polynomial 33, [88, 86, 3], ⟨18, true, (73043/250000)⟩⟩, ⟨.polynomial 35, [18, 9, 71], ⟨249, true, (419653/1000000)⟩⟩, ⟨.polynomial 61, [12, 84, 43], ⟨125, true, (399461/1000000)⟩⟩, ⟨.polynomial 38, [76, 74, 7], ⟨145, true, (77829/250000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (172171/250000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (172171/250000)⟩, ⟨145, true, (77829/250000)⟩, ⟨125, true, (399461/1000000)⟩, ⟨249, true, (419653/1000000)⟩, ⟨18, true, (73043/250000)⟩, ⟨45, true, (354287/1000000)⟩, ⟨39, true, (418193/1000000)⟩, ⟨34, true, (105111/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [71, 14, 94, 97, 25, 2, 1], ⟨156, true, (36033/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [72, 15, 95, 98, 93, 29, 28], ⟨169, true, (32327/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 88, 18, 99, 38, 33, 83], ⟨356, true, (96299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [73, 89, 19, 100, 41, 43, 82], ⟨367, true, (87923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 90, 20, 101, 24, 92, 76], ⟨567, true, (49691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 2, 29, 100, 37, 88, 82], ⟨468, true, (238323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 88, 26, 44, 38, 89, 83], ⟨478, true, (64043/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [74, 1, 98, 101, 12, 42], ⟨56, true, (26413/200000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (26413/200000)⟩, ⟨478, true, (64043/500000)⟩, ⟨468, true, (238323/1000000)⟩, ⟨567, true, (49691/500000)⟩, ⟨367, true, (87923/500000)⟩, ⟨356, true, (96299/250000)⟩, ⟨169, true, (32327/200000)⟩, ⟨156, true, (36033/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 34, 99, 0, 106, 39, 98], ⟨236, true, (12827/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 82, 46, 29, 107, 40, 99], ⟨237, true, (120337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [74, 88, 98, 32, 38, 37, 84], ⟨179, true, (32327/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [71, 86, 90, 64, 2, 25, 97], ⟨267, true, (52761/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [54, 7, 8, 94, 48, 4], ⟨57, true, (65491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 22, 89, 91, 20, 49, 109], ⟨37, true, (381139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [71, 23, 90, 92, 46, 49, 18], ⟨78, true, (15593/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 24, 91, 93, 9, 41, 23], ⟨678, true, (89769/500000)⟩⟩]
def state53 : List Endpoint := [⟨678, true, (89769/500000)⟩, ⟨78, true, (15593/40000)⟩, ⟨37, true, (381139/1000000)⟩, ⟨57, true, (65491/500000)⟩, ⟨267, true, (52761/500000)⟩, ⟨179, true, (32327/200000)⟩, ⟨237, true, (120337/500000)⟩, ⟨236, true, (12827/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨678, true, (89769/500000)⟩, ⟨78, true, (15593/40000)⟩, ⟨37, true, (381139/1000000)⟩, ⟨57, true, (65491/500000)⟩, ⟨267, true, (52761/500000)⟩, ⟨179, true, (32327/200000)⟩, ⟨237, true, (120337/500000)⟩, ⟨236, true, (12827/100000)⟩, ⟨478, true, (64043/500000)⟩, ⟨468, true, (238323/1000000)⟩, ⟨567, true, (49691/500000)⟩, ⟨169, true, (32327/200000)⟩, ⟨156, true, (36033/200000)⟩, ⟨134, false, (172171/250000)⟩, ⟨249, true, (419653/1000000)⟩, ⟨18, true, (73043/250000)⟩, ⟨39, true, (418193/1000000)⟩, ⟨47, true, (130309/1000000)⟩, ⟨279, true, (10619/62500)⟩, ⟨69, true, (26081/200000)⟩, ⟨358, true, (50179/500000)⟩, ⟨59, true, (27947/250000)⟩, ⟨356, false, (629271/1000000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨157, false, (69741/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 19, 20, 22, 26, 29, 32, 34, 37, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [27, 5, 46, 47, 65, 64, 19], ⟨67, true, (49779/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [28, 6, 47, 48, 61, 15], ⟨247, true, (156833/1000000)⟩⟩, ⟨.polynomial 42, [1, 12], ⟨35, true, (70579/100000)⟩⟩, ⟨.polynomial 43, [2, 13], ⟨58, true, (70579/100000)⟩⟩, ⟨.polynomial 62, [72, 3, 8], ⟨27, true, (1863/6250)⟩⟩, ⟨.polynomial 46, [22, 8, 54], ⟨45, true, (354291/1000000)⟩⟩, ⟨.polynomial 47, [71, 68, 15], ⟨48, true, (424323/1000000)⟩⟩, ⟨.polynomial 63, [13, 66, 60], ⟨235, true, (213337/500000)⟩⟩]
def state54 : List Endpoint := [⟨235, true, (213337/500000)⟩, ⟨48, true, (424323/1000000)⟩, ⟨45, true, (354291/1000000)⟩, ⟨27, true, (1863/6250)⟩, ⟨58, true, (70579/100000)⟩, ⟨35, true, (70579/100000)⟩, ⟨247, true, (156833/1000000)⟩, ⟨67, true, (49779/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [15, 66, 59], ⟨123, true, (31427/100000)⟩⟩, ⟨.polynomial 49, [7, 27, 55], ⟨249, true, (419737/1000000)⟩⟩, ⟨.polynomial 51, [68, 67, 21], ⟨129, true, (69527/200000)⟩⟩, ⟨.polynomial 53, [58, 57, 16], ⟨149, true, (69527/200000)⟩⟩, ⟨.polynomial 55, [22, 56, 12], ⟨568, true, (4649/12500)⟩⟩, ⟨.polynomial 0, [10, 76, 80, 34, 52], ⟨15, true, (115503/1000000)⟩⟩, ⟨.polynomial 1, [8, 76, 79, 10, 52], ⟨56, true, (132067/1000000)⟩⟩, ⟨.polynomial 3, [84, 35, 12, 76, 51], ⟨38, true, (12473/125000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (12473/125000)⟩, ⟨56, true, (132067/1000000)⟩, ⟨15, true, (115503/1000000)⟩, ⟨568, true, (4649/12500)⟩, ⟨149, true, (69527/200000)⟩, ⟨129, true, (69527/200000)⟩, ⟨249, true, (419737/1000000)⟩, ⟨123, true, (31427/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [76, 62, 6, 63, 43], ⟨247, true, (9803/62500)⟩⟩, ⟨.polynomial 8, [14, 62, 3, 69, 47], ⟨59, true, (11179/100000)⟩⟩, ⟨.polynomial 67, [15, 28, 3, 71, 40], ⟨57, true, (16373/125000)⟩⟩, ⟨.polynomial 11, [10, 7, 8, 74, 53], ⟨139, true, (7489/25000)⟩⟩, ⟨.polynomial 12, [4, 68, 16, 74, 58], ⟨358, true, (2509/25000)⟩⟩, ⟨.polynomial 57, [9, 87, 1, 86, 44, 85, 34], ⟨69, true, (65213/500000)⟩⟩, ⟨.polynomial 19, [77, 79, 10, 29, 45, 80, 51], ⟨246, true, (166589/1000000)⟩⟩, ⟨.polynomial 64, [75, 18, 5, 29, 39, 82, 63], ⟨279, true, (2127/12500)⟩⟩]
def state56 : List Endpoint := [⟨279, true, (2127/12500)⟩, ⟨246, true, (166589/1000000)⟩, ⟨69, true, (65213/500000)⟩, ⟨358, true, (2509/25000)⟩, ⟨139, true, (7489/25000)⟩, ⟨57, true, (16373/125000)⟩, ⟨59, true, (11179/100000)⟩, ⟨247, true, (9803/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 26, [10, 32, 39, 73, 20, 71, 50], ⟨47, true, (130341/1000000)⟩⟩, ⟨.polynomial 66, [16, 68, 5, 84, 14, 78, 50], ⟨239, true, (256423/1000000)⟩⟩, ⟨.polynomial 27, [86, 69, 14, 85, 15, 75, 59], ⟨157, true, (3133/25000)⟩⟩, ⟨.polynomial 58, [6, 91, 23, 78, 11, 39, 67], ⟨168, true, (106177/1000000)⟩⟩, ⟨.polynomial 31, [3, 9, 77], ⟨45, true, (14173/40000)⟩⟩, ⟨.polynomial 33, [93, 91, 1], ⟨18, true, (292177/1000000)⟩⟩, ⟨.polynomial 35, [13, 6, 76], ⟨249, true, (52501/125000)⟩⟩, ⟨.polynomial 38, [80, 78, 4], ⟨145, true, (7783/25000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (7783/25000)⟩, ⟨249, true, (52501/125000)⟩, ⟨18, true, (292177/1000000)⟩, ⟨45, true, (14173/40000)⟩, ⟨168, true, (106177/1000000)⟩, ⟨157, true, (3133/25000)⟩, ⟨239, true, (256423/1000000)⟩, ⟨47, true, (130341/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [0], ⟨134, false, (17217/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [75, 10, 98, 101, 96, 22, 21], ⟨169, true, (4041/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 91, 12, 102, 31, 26, 86], ⟨356, true, (15421/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 92, 13, 103, 37, 41, 85], ⟨367, true, (7049/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 93, 14, 104, 17, 95, 79], ⟨567, true, (99383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 2, 22, 103, 30, 91, 85], ⟨468, true, (238911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [78, 91, 19, 40, 31, 92, 86], ⟨478, true, (64099/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [77, 1, 101, 104, 10, 35], ⟨56, true, (16509/125000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (16509/125000)⟩, ⟨478, true, (64099/500000)⟩, ⟨468, true, (238911/1000000)⟩, ⟨567, true, (99383/1000000)⟩, ⟨367, true, (7049/40000)⟩, ⟨356, true, (15421/40000)⟩, ⟨169, true, (4041/25000)⟩, ⟨134, false, (17217/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨56, true, (16509/125000)⟩, ⟨478, true, (64099/500000)⟩, ⟨468, true, (238911/1000000)⟩, ⟨567, true, (99383/1000000)⟩, ⟨367, true, (7049/40000)⟩, ⟨356, true, (15421/40000)⟩, ⟨169, true, (4041/25000)⟩, ⟨134, false, (17217/25000)⟩, ⟨249, true, (52501/125000)⟩, ⟨18, true, (292177/1000000)⟩, ⟨168, true, (106177/1000000)⟩, ⟨157, true, (3133/25000)⟩, ⟨239, true, (256423/1000000)⟩, ⟨47, true, (130341/1000000)⟩, ⟨279, true, (2127/12500)⟩, ⟨69, true, (65213/500000)⟩, ⟨358, true, (2509/25000)⟩, ⟨57, true, (16373/125000)⟩, ⟨59, true, (11179/100000)⟩, ⟨247, true, (9803/62500)⟩, ⟨568, true, (4649/12500)⟩, ⟨149, true, (69527/200000)⟩, ⟨129, true, (69527/200000)⟩, ⟨235, true, (213337/500000)⟩, ⟨48, true, (424323/1000000)⟩, ⟨58, true, (70579/100000)⟩, ⟨35, true, (70579/100000)⟩, ⟨78, true, (15593/40000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 27, 28, 29, 32, 33, 36, 37, 41, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [41, 2, 65, 68, 43, 59, 16], ⟨356, false, (62927/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [41, 21, 66, 1, 73, 24, 65], ⟨236, true, (25683/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [42, 49, 29, 19, 74, 25, 66], ⟨237, true, (30181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [42, 55, 65, 22, 25, 24, 51], ⟨179, true, (4041/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 7, 8, 60, 30, 4], ⟨57, true, (130987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 16, 55, 57, 29, 30, 14], ⟨78, true, (195033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 17, 56, 58, 8, 26, 16], ⟨678, true, (179733/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 3, 56, 57, 75, 74, 22], ⟨67, true, (99561/1000000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (99561/1000000)⟩, ⟨678, true, (179733/1000000)⟩, ⟨78, true, (195033/500000)⟩, ⟨57, true, (130987/1000000)⟩, ⟨179, true, (4041/25000)⟩, ⟨237, true, (30181/125000)⟩, ⟨236, true, (25683/200000)⟩, ⟨356, false, (62927/100000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [39, 4, 57, 58, 71, 16], ⟨247, true, (31379/200000)⟩⟩, ⟨.polynomial 42, [1, 12], ⟨35, true, (352897/500000)⟩⟩, ⟨.polynomial 43, [2, 13], ⟨58, true, (352897/500000)⟩⟩, ⟨.polynomial 46, [24, 6, 63], ⟨45, true, (44291/125000)⟩⟩, ⟨.polynomial 47, [80, 77, 14], ⟨48, true, (424911/1000000)⟩⟩, ⟨.polynomial 63, [10, 75, 69], ⟨235, true, (53431/125000)⟩⟩, ⟨.polynomial 48, [12, 75, 68], ⟨123, true, (62883/200000)⟩⟩, ⟨.polynomial 49, [6, 29, 64], ⟨249, true, (84011/200000)⟩⟩]
def state60 : List Endpoint := [⟨249, true, (84011/200000)⟩, ⟨123, true, (62883/200000)⟩, ⟨235, true, (53431/125000)⟩, ⟨48, true, (424911/1000000)⟩, ⟨45, true, (44291/125000)⟩, ⟨58, true, (352897/500000)⟩, ⟨35, true, (352897/500000)⟩, ⟨247, true, (31379/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 51, [77, 76, 22], ⟨129, true, (8691/25000)⟩⟩, ⟨.polynomial 53, [67, 66, 13], ⟨149, true, (8691/25000)⟩⟩, ⟨.polynomial 55, [21, 65, 11], ⟨568, true, (93029/250000)⟩⟩, ⟨.polynomial 0, [9, 85, 89, 37, 61], ⟨15, true, (7219/62500)⟩⟩, ⟨.polynomial 1, [8, 85, 88, 9, 61], ⟨56, true, (132073/1000000)⟩⟩, ⟨.polynomial 5, [84, 70, 5, 71, 52], ⟨247, true, (19613/125000)⟩⟩, ⟨.polynomial 8, [12, 70, 2, 77, 56], ⟨59, true, (111791/1000000)⟩⟩, ⟨.polynomial 11, [8, 5, 6, 81, 61], ⟨139, true, (149811/500000)⟩⟩]
def state61 : List Endpoint := [⟨139, true, (149811/500000)⟩, ⟨59, true, (111791/1000000)⟩, ⟨247, true, (19613/125000)⟩, ⟨56, true, (132073/1000000)⟩, ⟨15, true, (7219/62500)⟩, ⟨568, true, (93029/250000)⟩, ⟨149, true, (8691/25000)⟩, ⟨129, true, (8691/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨139, true, (149811/500000)⟩, ⟨59, true, (111791/1000000)⟩, ⟨247, true, (19613/125000)⟩, ⟨56, true, (132073/1000000)⟩, ⟨15, true, (7219/62500)⟩, ⟨568, true, (93029/250000)⟩, ⟨149, true, (8691/25000)⟩, ⟨129, true, (8691/25000)⟩, ⟨235, true, (53431/125000)⟩, ⟨48, true, (424911/1000000)⟩, ⟨58, true, (352897/500000)⟩, ⟨35, true, (352897/500000)⟩, ⟨78, true, (195033/500000)⟩, ⟨57, true, (130987/1000000)⟩, ⟨236, true, (25683/200000)⟩, ⟨478, true, (64099/500000)⟩, ⟨567, true, (99383/1000000)⟩, ⟨356, true, (15421/40000)⟩, ⟨134, false, (17217/25000)⟩, ⟨18, true, (292177/1000000)⟩, ⟨239, true, (256423/1000000)⟩, ⟨349, true, (3983/12500)⟩, ⟨347, true, (829/6250)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 18, 19, 22, 25, 27, 29, 31, 33, 36, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 13, [20, 39, 7, 46, 25], ⟨259, true, (21891/125000)⟩⟩, ⟨.polynomial 57, [7, 60, 1, 59, 22, 58, 19], ⟨69, true, (32609/250000)⟩⟩, ⟨.polynomial 19, [51, 52, 8, 16, 23, 53, 27], ⟨246, true, (166663/1000000)⟩⟩, ⟨.polynomial 68, [42, 17, 10, 20, 2, 48, 31], ⟨369, true, (195229/1000000)⟩⟩, ⟨.polynomial 26, [8, 19, 23, 47, 14, 45, 27], ⟨47, true, (65179/500000)⟩⟩, ⟨.polynomial 27, [58, 42, 11, 57, 12, 48, 34], ⟨157, true, (125321/1000000)⟩⟩, ⟨.polynomial 60, [65, 4, 2], ⟨39, true, (83733/200000)⟩⟩, ⟨.polynomial 31, [2, 20, 50], ⟨45, true, (70869/200000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (70869/200000)⟩, ⟨39, true, (83733/200000)⟩, ⟨157, true, (125321/1000000)⟩, ⟨47, true, (65179/500000)⟩, ⟨369, true, (195229/1000000)⟩, ⟨246, true, (166663/1000000)⟩, ⟨69, true, (32609/250000)⟩, ⟨259, true, (21891/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 38, [51, 49, 2], ⟨145, true, (311321/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (688679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [46, 7, 68, 71, 66, 17, 16], ⟨169, true, (80821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 61, 9, 72, 22, 19, 57], ⟨356, true, (385711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 0, 15, 71, 21, 60, 54], ⟨468, true, (5981/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [45, 0, 68, 71, 5, 23], ⟨56, true, (5283/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 19, 69, 0, 76, 22, 68], ⟨236, true, (128497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 53, 27, 28, 77, 23, 69], ⟨237, true, (48377/200000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (48377/200000)⟩, ⟨236, true, (128497/1000000)⟩, ⟨56, true, (5283/40000)⟩, ⟨468, true, (5981/25000)⟩, ⟨356, true, (385711/1000000)⟩, ⟨169, true, (80821/500000)⟩, ⟨134, false, (688679/1000000)⟩, ⟨145, true, (311321/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨237, true, (48377/200000)⟩, ⟨236, true, (128497/1000000)⟩, ⟨468, true, (5981/25000)⟩, ⟨169, true, (80821/500000)⟩, ⟨134, false, (688679/1000000)⟩, ⟨39, true, (83733/200000)⟩, ⟨246, true, (166663/1000000)⟩, ⟨69, true, (32609/250000)⟩, ⟨59, true, (111791/1000000)⟩, ⟨247, true, (19613/125000)⟩, ⟨149, true, (8691/25000)⟩, ⟨129, true, (8691/25000)⟩, ⟨567, true, (99383/1000000)⟩, ⟨347, true, (829/6250)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨135, false, (437709/500000)⟩, ⟨349, false, (80749755143/100000000000)⟩, ⟨245, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 5, 6, 9, 13, 14, 17, 18, 22, 23, 32, 38, 40, 42, 43, 46, 49, 50, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [17, 24, 32, 9, 11, 10, 21], ⟨179, true, (80821/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [17, 23, 26, 14, 2, 7, 31], ⟨267, true, (26393/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [16, 1, 24, 25, 39, 38, 9], ⟨67, true, (99563/1000000)⟩⟩, ⟨.polynomial 42, [0, 15], ⟨35, true, (176449/250000)⟩⟩, ⟨.polynomial 43, [1, 16], ⟨58, true, (176449/250000)⟩⟩, ⟨.polynomial 62, [44, 2, 3], ⟨27, true, (59627/200000)⟩⟩, ⟨.polynomial 47, [43, 40, 8], ⟨48, true, (10631/25000)⟩⟩, ⟨.polynomial 63, [7, 39, 35], ⟨235, true, (85577/200000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (85577/200000)⟩, ⟨48, true, (10631/25000)⟩, ⟨27, true, (59627/200000)⟩, ⟨58, true, (176449/250000)⟩, ⟨35, true, (176449/250000)⟩, ⟨67, true, (99563/1000000)⟩, ⟨267, true, (26393/250000)⟩, ⟨179, true, (80821/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [39, 38, 11], ⟨129, true, (173821/500000)⟩⟩, ⟨.polynomial 53, [32, 31, 8], ⟨149, true, (173821/500000)⟩⟩, ⟨.polynomial 0, [6, 45, 48, 18, 28], ⟨15, true, (23101/200000)⟩⟩, ⟨.polynomial 8, [7, 32, 0, 38, 26], ⟨59, true, (6987/62500)⟩⟩, ⟨.polynomial 64, [39, 6, 0, 12, 17, 44, 31], ⟨279, true, (85191/500000)⟩⟩]
def state65 : List Endpoint := [⟨279, true, (85191/500000)⟩, ⟨59, true, (6987/62500)⟩, ⟨15, true, (23101/200000)⟩, ⟨149, true, (173821/500000)⟩, ⟨129, true, (173821/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-10631/25000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-176449/250000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-85577/200000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-173821/500000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688679/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-173821/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-85191/500000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6]), (1,[1])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (10631/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((10631/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (176449/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((176449/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (85577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((85577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (173821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((173821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (688679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688679/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (173821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((173821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (85191/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((85191/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((66879/500000),(93517/200000)), ((87607/500000),(430777/1000000)), ((301511/500000),(171371/200000)), ((555697/1000000),(783447/1000000)), ((555697/1000000),(171371/200000)), ((555697/1000000),(783447/1000000)), ((87607/500000),(411821/1000000)), ((113313/500000),(252529/500000)), ((252499/500000),(765553/1000000)), ((64533/100000),(167893/200000)), ((39097/50000),1), ((66879/500000),(363213/1000000)), ((279351/1000000),(31657/55000)), ((898523/1000000),1)]

def box0 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(447533/1000000)), ((551969/1000000),(437709/500000)), ((546717/1000000),(5107/6250)), ((212349/500000),(437709/500000)), ((265221/500000),(436607/500000)), ((31023/250000),(57883/125000)), ((8671/40000),(607747/1000000)), ((3013/8000),(220/251)), ((106151/200000),(220/251)), ((73789/100000),1), ((4951/40000),(222513/500000)), ((16201/62500),(31657/55000)), ((356391/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(55451/100000)⟩, ⟨1,3,true,(546717/1000000)⟩, ⟨1,11,false,(222513/500000)⟩, ⟨2,10,true,(73789/100000)⟩, ⟨3,1,false,(447533/1000000)⟩, ⟨3,2,true,(551969/1000000)⟩, ⟨4,12,true,(16201/62500)⟩, ⟨5,3,false,(5107/6250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(447533/1000000)), ((551969/1000000),(437709/500000)), ((546717/1000000),(5107/6250)), ((228637/500000),(437709/500000)), ((265221/500000),(1273/1600)), ((73681/500000),(57883/125000)), ((8671/40000),(112717/200000)), ((3013/8000),(220/251)), ((629571/1000000),(849281/1000000)), ((73789/100000),1), ((4951/40000),(222513/500000)), ((16201/62500),(31657/55000)), ((441151/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(1273/1600)⟩, ⟨6,13,true,(441151/500000)⟩, ⟨7,4,true,(228637/500000)⟩, ⟨8,6,true,(138423/1000000)⟩, ⟨9,7,false,(112717/200000)⟩, ⟨10,9,false,(849281/1000000)⟩, ⟨11,9,true,(629571/1000000)⟩, ⟨12,6,true,(73681/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(447533/1000000)), ((551969/1000000),(861577/1000000)), ((546717/1000000),(1273/1600)), ((228637/500000),(861577/1000000)), ((546717/1000000),(1273/1600)), ((73681/500000),(4267/10000)), ((8671/40000),(112717/200000)), ((8537/20000),(391209/500000)), ((629571/1000000),(849281/1000000)), ((73789/100000),1), ((4951/40000),(222513/500000)), ((16201/62500),(31657/55000)), ((441151/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(4267/10000)⟩, ⟨14,8,false,(391209/500000)⟩, ⟨15,8,true,(379541/1000000)⟩, ⟨16,8,true,(8537/20000)⟩, ⟨17,3,false,(1273/1600)⟩, ⟨17,5,true,(546717/1000000)⟩, ⟨18,2,false,(861577/1000000)⟩, ⟨19,4,false,(861577/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32553/250000),(55451/100000)), ((73681/500000),(447533/1000000)), ((587261/1000000),(861577/1000000)), ((546717/1000000),(1273/1600)), ((546717/1000000),(861577/1000000)), ((546717/1000000),(1273/1600)), ((73681/500000),(4267/10000)), ((8671/40000),(278283/500000)), ((114111/250000),(391209/500000)), ((629571/1000000),(849281/1000000)), ((73789/100000),1), ((4951/40000),(222513/500000)), ((16201/62500),(31657/55000)), ((441151/500000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(92877/200000)⟩, ⟨21,1,true,(138423/1000000)⟩, ⟨22,1,true,(73681/500000)⟩, ⟨23,4,true,(546717/1000000)⟩, ⟨24,2,true,(587261/1000000)⟩, ⟨25,8,true,(114111/250000)⟩, ⟨26,7,false,(278283/500000)⟩, ⟨27,0,true,(32553/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32553/250000),(471801/1000000)), ((73681/500000),(108423/250000)), ((587261/1000000),(430119/500000)), ((109803/200000),(1273/1600)), ((546717/1000000),(861577/1000000)), ((546717/1000000),(1273/1600)), ((73681/500000),(4267/10000)), ((8671/40000),(278283/500000)), ((114111/250000),(391209/500000)), ((629571/1000000),(849281/1000000)), ((153709/200000),1), ((32553/250000),(74077/200000)), ((276297/1000000),(31657/55000)), ((441151/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,false,(471801/1000000)⟩, ⟨1,3,true,(109803/200000)⟩, ⟨1,11,false,(74077/200000)⟩, ⟨2,10,true,(153709/200000)⟩, ⟨28,11,true,(32553/250000)⟩, ⟨3,1,false,(108423/250000)⟩, ⟨4,12,true,(276297/1000000)⟩, ⟨29,2,false,(430119/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32553/250000),(471801/1000000)), ((73681/500000),(108423/250000)), ((587261/1000000),(430119/500000)), ((109803/200000),(788453/1000000)), ((546717/1000000),(861577/1000000)), ((546717/1000000),(792509/1000000)), ((73681/500000),(4267/10000)), ((55803/250000),(3429/6250)), ((114111/250000),(391209/500000)), ((128153/200000),(420551/500000)), ((771699/1000000),1), ((32553/250000),(74077/200000)), ((276297/1000000),(31657/55000)), ((894993/1000000),1)]
def cutGroup5 : List Cut := [⟨29,10,true,(771699/1000000)⟩, ⟨5,3,false,(788453/1000000)⟩, ⟨6,5,false,(792509/1000000)⟩, ⟨6,13,true,(894993/1000000)⟩, ⟨9,7,false,(3429/6250)⟩, ⟨10,9,false,(420551/500000)⟩, ⟨11,9,true,(128153/200000)⟩, ⟨30,7,true,(55803/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((130457/1000000),(471801/1000000)), ((73681/500000),(108423/250000)), ((587261/1000000),(430119/500000)), ((109803/200000),(788453/1000000)), ((546717/1000000),(430119/500000)), ((109803/200000),(792509/1000000)), ((81347/500000),(418539/1000000)), ((55803/250000),(511333/1000000)), ((248127/500000),(153673/200000)), ((128153/200000),(420551/500000)), ((771699/1000000),1), ((32553/250000),(74077/200000)), ((276297/1000000),(31657/55000)), ((894993/1000000),1)]
def cutGroup6 : List Cut := [⟨12,6,true,(81347/500000)⟩, ⟨13,6,false,(418539/1000000)⟩, ⟨14,8,false,(153673/200000)⟩, ⟨31,7,false,(511333/1000000)⟩, ⟨16,8,true,(248127/500000)⟩, ⟨17,5,true,(109803/200000)⟩, ⟨32,4,false,(430119/500000)⟩, ⟨33,0,true,(130457/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66813/500000),(93517/200000)), ((81347/500000),(108423/250000)), ((74167/125000),(429331/500000)), ((109803/200000),(788453/1000000)), ((109803/200000),(429331/500000)), ((109803/200000),(792509/1000000)), ((81347/500000),(418539/1000000)), ((55803/250000),(511333/1000000)), ((248127/500000),(153673/200000)), ((128153/200000),(420551/500000)), ((771699/1000000),1), ((130457/1000000),(74077/200000)), ((276297/1000000),(31657/55000)), ((894993/1000000),1)]
def cutGroup7 : List Cut := [⟨34,11,true,(130457/1000000)⟩, ⟨18,2,false,(429331/500000)⟩, ⟨19,4,false,(429331/500000)⟩, ⟨22,1,true,(81347/500000)⟩, ⟨23,4,true,(109803/200000)⟩, ⟨24,2,true,(74167/125000)⟩, ⟨27,0,true,(66813/500000)⟩, ⟨0,0,false,(93517/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66813/500000),(93517/200000)), ((81347/500000),(430777/1000000)), ((74167/125000),(428989/500000)), ((555697/1000000),(784403/1000000)), ((109803/200000),(429331/500000)), ((109803/200000),(792509/1000000)), ((81347/500000),(418539/1000000)), ((55803/250000),(511333/1000000)), ((248127/500000),(153673/200000)), ((128153/200000),(420551/500000)), ((39097/50000),1), ((66813/500000),(363213/1000000)), ((279351/1000000),(31657/55000)), ((894993/1000000),1)]
def cutGroup8 : List Cut := [⟨1,3,true,(555697/1000000)⟩, ⟨1,11,false,(363213/1000000)⟩, ⟨2,10,true,(39097/50000)⟩, ⟨28,11,true,(66813/500000)⟩, ⟨3,1,false,(430777/1000000)⟩, ⟨4,12,true,(279351/1000000)⟩, ⟨29,2,false,(428989/500000)⟩, ⟨5,3,false,(784403/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66813/500000),(93517/200000)), ((81347/500000),(430777/1000000)), ((74167/125000),(428989/500000)), ((555697/1000000),(784403/1000000)), ((109803/200000),(429331/500000)), ((109803/200000),(783447/1000000)), ((87607/500000),(411821/1000000)), ((113313/500000),(511333/1000000)), ((248127/500000),(765553/1000000)), ((64533/100000),(167893/200000)), ((39097/50000),1), ((66813/500000),(363213/1000000)), ((279351/1000000),(31657/55000)), ((898523/1000000),1)]
def cutGroup9 : List Cut := [⟨6,5,false,(783447/1000000)⟩, ⟨6,13,true,(898523/1000000)⟩, ⟨10,9,false,(167893/200000)⟩, ⟨11,9,true,(64533/100000)⟩, ⟨30,7,true,(113313/500000)⟩, ⟨12,6,true,(87607/500000)⟩, ⟨13,6,false,(411821/1000000)⟩, ⟨14,8,false,(765553/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66879/500000),(93517/200000)), ((81347/500000),(430777/1000000)), ((74167/125000),(171371/200000)), ((555697/1000000),(783447/1000000)), ((109803/200000),(428989/500000)), ((555697/1000000),(783447/1000000)), ((87607/500000),(411821/1000000)), ((113313/500000),(252529/500000)), ((252499/500000),(765553/1000000)), ((64533/100000),(167893/200000)), ((39097/50000),1), ((66879/500000),(363213/1000000)), ((279351/1000000),(31657/55000)), ((898523/1000000),1)]
def cutGroup10 : List Cut := [⟨31,7,false,(252529/500000)⟩, ⟨16,8,true,(252499/500000)⟩, ⟨17,3,false,(783447/1000000)⟩, ⟨17,5,true,(555697/1000000)⟩, ⟨32,4,false,(428989/500000)⟩, ⟨33,0,true,(66879/500000)⟩, ⟨34,11,true,(66879/500000)⟩, ⟨18,2,false,(171371/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,4,false,(171371/200000)⟩, ⟨22,1,true,(87607/500000)⟩, ⟨23,4,true,(555697/1000000)⟩, ⟨24,2,true,(301511/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17165681761/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((32032050843/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((87687593819/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-47923394139/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((21986054963/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-74082707517/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-10312229637/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-52510511751/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((6858662639/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-3345982603/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-1665173641/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-50639/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-511056259511/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-101797764659/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-18525082383/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-19288552267/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (161168708369/200000000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171371/200000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨125, false, (382293265433/500000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (22637814829/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (128847388383/1000000000000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨345, true, (28629/200000)⟩, ⟨289, true, (57845268761/220000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (386647261651/1000000000000)⟩, ⟨249, true, (1094535907407/2750000000000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (194098249829/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (161168708369/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((161168708369/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (444303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((444303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (444303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((444303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (171371/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171371/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (650557073937/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((650557073937/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (5986462904291/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((5986462904291/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (382293265433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((382293265433/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (766917381511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((766917381511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (783447/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((783447/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (613352738349/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((613352738349/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (534029596527/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((534029596527/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (681641/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((681641/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (534029596527/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((534029596527/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (433121/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((433121/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (649689/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((649689/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (631771763517/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((631771763517/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (901155707921/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((901155707921/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (171371/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((171371/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (73823293401/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((73823293401/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1096668234001/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1096668234001/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (63000468163/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((63000468163/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (301825542387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((301825542387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (22637814829/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-22637814829/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (128847388383/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-128847388383/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (555697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-555697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (28629/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28629/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (57845268761/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-57845268761/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (386647261651/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-386647261651/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1094535907407/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1094535907407/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (555697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-555697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (194098249829/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-194098249829/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [[(-1,[25, 358]), (1,[35, 258]), (-1,[58, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 2 3 8 9
def clause : Clause := [[(-1,[238, 59]), (-1,[389, 25]), (1,[289, 35]), (-1,[239, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (-1,[357, 467]), (1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 7 3 4 1 6
def clause : Clause := [[(-1,[134, 67]), (1,[146, 37]), (-1,[136, 47]), (-1,[346, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,4,1,7,8⟩
def clause : Clause := [[(1,[14, 78]), (-1,[47, 18]), (-1,[48, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(1,[346, 568]), (-1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [39, 31, 26], ⟨349, true, (314847/1000000)⟩⟩, ⟨.polynomial 1, [3, 31, 29], ⟨157, false, (258303/1000000)⟩⟩, ⟨.polynomial 2, [3, 30, 28], ⟨179, false, (258303/1000000)⟩⟩, ⟨.polynomial 3, [67, 57, 66, 59, 20], ⟨15, true, (22091/200000)⟩⟩, ⟨.polynomial 4, [65, 57, 64, 61, 19], ⟨56, true, (1741/12500)⟩⟩, ⟨.polynomial 5, [54, 48, 53, 50, 11], ⟨246, true, (6519/40000)⟩⟩, ⟨.polynomial 6, [74, 40, 70, 56, 18], ⟨38, true, (53687/500000)⟩⟩, ⟨.polynomial 7, [59, 45, 57, 47, 20], ⟨138, true, (1817/12500)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (1817/12500)⟩, ⟨38, true, (53687/500000)⟩, ⟨246, true, (6519/40000)⟩, ⟨56, true, (1741/12500)⟩, ⟨15, true, (22091/200000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨157, false, (258303/1000000)⟩, ⟨349, true, (314847/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 34, 56, 36, 9], ⟨247, true, (199627/1000000)⟩⟩, ⟨.polynomial 9, [49, 35, 8, 37, 10], ⟨347, true, (182219/1000000)⟩⟩, ⟨.polynomial 10, [77, 45, 74, 56, 22], ⟨57, true, (132751/1000000)⟩⟩, ⟨.polynomial 11, [75, 36, 7, 44, 15], ⟨59, true, (111289/1000000)⟩⟩, ⟨.polynomial 12, [59, 47, 58, 49, 10], ⟨235, true, (342973/1000000)⟩⟩, ⟨.polynomial 13, [60, 36, 59, 38, 11], ⟨259, true, (172693/1000000)⟩⟩, ⟨.polynomial 14, [77, 41, 68, 54, 17], ⟨14, true, (187711/1000000)⟩⟩, ⟨.polynomial 15, [78, 40, 69, 52, 18], ⟨15, true, (113883/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (113883/1000000)⟩, ⟨14, true, (187711/1000000)⟩, ⟨259, true, (172693/1000000)⟩, ⟨235, true, (342973/1000000)⟩, ⟨59, true, (111289/1000000)⟩, ⟨57, true, (132751/1000000)⟩, ⟨347, true, (182219/1000000)⟩, ⟨247, true, (199627/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 48, 61, 56, 27], ⟨146, true, (96773/500000)⟩⟩, ⟨.polynomial 17, [69, 44, 61, 57, 26], ⟨139, true, (297251/1000000)⟩⟩, ⟨.polynomial 18, [11, 47, 75, 56, 33], ⟨358, true, (114713/1000000)⟩⟩, ⟨.polynomial 19, [64, 77, 62, 4, 63, 79, 41], ⟨169, true, (57443/500000)⟩⟩, ⟨.polynomial 20, [47, 86, 64, 80, 68, 75, 29], ⟨69, true, (28371/250000)⟩⟩, ⟨.polynomial 21, [49, 7, 47, 68, 48, 67, 31], ⟨179, true, (127113/1000000)⟩⟩, ⟨.polynomial 22, [59, 65, 47, 73, 55, 67, 25], ⟨256, true, (63209/500000)⟩⟩, ⟨.polynomial 23, [83, 65, 76, 71, 82, 66, 43], ⟨468, true, (175361/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (175361/1000000)⟩, ⟨256, true, (63209/500000)⟩, ⟨179, true, (127113/1000000)⟩, ⟨69, true, (28371/250000)⟩, ⟨169, true, (57443/500000)⟩, ⟨358, true, (114713/1000000)⟩, ⟨139, true, (297251/1000000)⟩, ⟨146, true, (96773/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 52, 59, 73, 70, 64, 26], ⟨237, true, (304423/1000000)⟩⟩, ⟨.polynomial 25, [71, 52, 48, 74, 11, 53, 27], ⟨279, true, (210863/1000000)⟩⟩, ⟨.polynomial 26, [62, 54, 50, 66, 61, 9, 28], ⟨367, true, (53807/250000)⟩⟩, ⟨.polynomial 27, [91, 55, 11, 17, 90, 57, 31], ⟨47, true, (4057/31250)⟩⟩, ⟨.polynomial 28, [77, 51, 55, 74, 72, 58, 36], ⟨157, true, (33763/250000)⟩⟩, ⟨.polynomial 29, [95, 89, 23], ⟨24, true, (13959/40000)⟩⟩, ⟨.polynomial 30, [2, 19, 60], ⟨45, true, (14223/40000)⟩⟩, ⟨.polynomial 31, [91, 84, 7], ⟨48, true, (361361/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (361361/1000000)⟩, ⟨45, true, (14223/40000)⟩, ⟨24, true, (13959/40000)⟩, ⟨157, true, (33763/250000)⟩, ⟨47, true, (4057/31250)⟩, ⟨367, true, (53807/250000)⟩, ⟨279, true, (210863/1000000)⟩, ⟨237, true, (304423/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 78, 67], ⟨235, true, (490423/1000000)⟩⟩, ⟨.polynomial 33, [24, 7, 59], ⟨249, true, (50349/100000)⟩⟩, ⟨.polynomial 34, [79, 77, 14], ⟨129, true, (150443/500000)⟩⟩, ⟨.polynomial 35, [25, 66, 61], ⟨349, true, (368219/1000000)⟩⟩, ⟨.polynomial 36, [66, 64, 7], ⟨145, true, (80263/250000)⟩⟩, ⟨.polynomial 37, [65, 63, 15], ⟨149, true, (313113/1000000)⟩⟩, ⟨.polynomial 38, [8, 53], ⟨28, true, (127347/1000000)⟩⟩, ⟨.polynomial 39, [6, 49], ⟨234, true, (196383/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (196383/1000000)⟩, ⟨28, true, (127347/1000000)⟩, ⟨149, true, (313113/1000000)⟩, ⟨145, true, (80263/250000)⟩, ⟨349, true, (368219/1000000)⟩, ⟨129, true, (150443/500000)⟩, ⟨249, true, (50349/100000)⟩, ⟨235, true, (490423/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [3], ⟨134, false, (169737/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [63, 35, 101, 107, 95, 6, 3], ⟨169, true, (79469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [62, 85, 21, 108, 107, 2, 6], ⟨346, true, (264227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 86, 22, 109, 107, 10, 76], ⟨356, true, (101139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 87, 23, 110, 33, 90, 67], ⟨567, true, (1569/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [64, 2, 105, 107, 29, 82, 8], ⟨156, true, (19693/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 2, 41, 108, 14, 84, 75], ⟨468, true, (27463/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [65, 3, 42, 109, 104, 28], ⟨568, true, (346311/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (346311/1000000)⟩, ⟨468, true, (27463/125000)⟩, ⟨156, true, (19693/100000)⟩, ⟨567, true, (1569/15625)⟩, ⟨356, true, (101139/250000)⟩, ⟨346, true, (264227/1000000)⟩, ⟨169, true, (79469/500000)⟩, ⟨134, false, (169737/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨568, true, (346311/1000000)⟩, ⟨468, true, (27463/125000)⟩, ⟨156, true, (19693/100000)⟩, ⟨567, true, (1569/15625)⟩, ⟨356, true, (101139/250000)⟩, ⟨169, true, (79469/500000)⟩, ⟨134, false, (169737/250000)⟩, ⟨234, true, (196383/1000000)⟩, ⟨28, true, (127347/1000000)⟩, ⟨149, true, (313113/1000000)⟩, ⟨349, true, (368219/1000000)⟩, ⟨129, true, (150443/500000)⟩, ⟨249, true, (50349/100000)⟩, ⟨235, true, (490423/1000000)⟩, ⟨45, true, (14223/40000)⟩, ⟨157, true, (33763/250000)⟩, ⟨47, true, (4057/31250)⟩, ⟨367, true, (53807/250000)⟩, ⟨279, true, (210863/1000000)⟩, ⟨237, true, (304423/1000000)⟩, ⟨256, true, (63209/500000)⟩, ⟨358, true, (114713/1000000)⟩, ⟨139, true, (297251/1000000)⟩, ⟨59, true, (111289/1000000)⟩, ⟨247, true, (199627/1000000)⟩, ⟨138, true, (1817/12500)⟩, ⟨38, true, (53687/500000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨158, false, (161168708369/200000000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171371/200000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨125, false, (382293265433/500000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (22637814829/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨345, true, (28629/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 29, 30, 36, 39, 40, 41, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 83, 85, 86, 88, 89, 91, 93, 94, 97, 98, 101, 102, 103, 105, 108, 112, 114, 116] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [43, 1, 70, 74, 14, 73], ⟨56, true, (150241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [44, 2, 71, 75, 47, 65, 22], ⟨356, false, (114927/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [45, 3, 72, 76, 44, 57], ⟨568, false, (604933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [45, 3, 73, 2, 78, 29], ⟨36, true, (9313/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [46, 4, 74, 3, 81, 17, 73], ⟨236, true, (135667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [45, 65, 72, 24, 82, 51], ⟨37, false, (152589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [46, 66, 73, 25, 14, 32, 48], ⟨78, false, (298923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [45, 63, 74, 31, 18, 16, 59], ⟨179, true, (31579/200000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (31579/200000)⟩, ⟨78, false, (298923/500000)⟩, ⟨37, false, (152589/250000)⟩, ⟨236, true, (135667/1000000)⟩, ⟨36, true, (9313/100000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨356, false, (114927/200000)⟩, ⟨56, true, (150241/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [43, 10, 74, 28, 77, 29, 33], ⟨368, true, (52149/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 14, 74, 75, 16, 72, 19], ⟨346, true, (71787/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 13, 27, 70, 85, 9], ⟨57, true, (14559/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 26, 65, 67, 85, 10, 83], ⟨67, true, (104981/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 27, 66, 68, 2, 16, 70], ⟨367, true, (217227/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [42, 5, 66, 67, 81, 25], ⟨247, true, (44341/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [43, 6, 67, 68, 77, 24], ⟨347, true, (19339/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [44, 7, 68, 69, 45, 67], ⟨157, false, (238837/1000000)⟩⟩]
def state7 : List Endpoint := [⟨157, false, (238837/1000000)⟩, ⟨347, true, (19339/100000)⟩, ⟨247, true, (44341/200000)⟩, ⟨367, true, (217227/1000000)⟩, ⟨67, true, (104981/1000000)⟩, ⟨57, true, (14559/100000)⟩, ⟨346, true, (71787/250000)⟩, ⟨368, true, (52149/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [4, 19], ⟨35, true, (712247/1000000)⟩⟩, ⟨.polynomial 42, [5, 20], ⟨58, true, (712247/1000000)⟩⟩, ⟨.polynomial 43, [94, 17, 38], ⟨25, true, (369659/1000000)⟩⟩, ⟨.polynomial 44, [15, 91, 77], ⟨13, true, (27913/100000)⟩⟩, ⟨.polynomial 45, [36, 9, 76], ⟨45, true, (184207/500000)⟩⟩, ⟨.polynomial 46, [95, 91, 22], ⟨48, true, (50713/125000)⟩⟩, ⟨.polynomial 47, [17, 88, 80], ⟨123, true, (321667/1000000)⟩⟩, ⟨.polynomial 48, [9, 41, 76], ⟨249, true, (8212/15625)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (8212/15625)⟩, ⟨123, true, (321667/1000000)⟩, ⟨48, true, (50713/125000)⟩, ⟨45, true, (184207/500000)⟩, ⟨13, true, (27913/100000)⟩, ⟨25, true, (369659/1000000)⟩, ⟨58, true, (712247/1000000)⟩, ⟨35, true, (712247/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [90, 89, 29], ⟨129, true, (172469/500000)⟩⟩, ⟨.polynomial 0, [10, 82, 78], ⟨349, true, (37939/100000)⟩⟩, ⟨.polynomial 50, [86, 13, 29], ⟨356, true, (410643/1000000)⟩⟩, ⟨.polynomial 2, [81, 80, 19], ⟨149, true, (68779/200000)⟩⟩, ⟨.polynomial 3, [11, 99, 8, 51, 73], ⟨15, true, (118773/1000000)⟩⟩, ⟨.polynomial 51, [12, 99, 55, 28, 71], ⟨36, true, (95089/1000000)⟩⟩, ⟨.polynomial 4, [9, 100, 104, 12, 73], ⟨56, true, (154691/1000000)⟩⟩, ⟨.polynomial 6, [108, 52, 14, 100, 71], ⟨38, true, (56413/500000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (56413/500000)⟩, ⟨56, true, (154691/1000000)⟩, ⟨36, true, (95089/1000000)⟩, ⟨15, true, (118773/1000000)⟩, ⟨149, true, (68779/200000)⟩, ⟨356, true, (410643/1000000)⟩, ⟨349, true, (37939/100000)⟩, ⟨129, true, (172469/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨38, true, (56413/500000)⟩, ⟨56, true, (154691/1000000)⟩, ⟨36, true, (95089/1000000)⟩, ⟨15, true, (118773/1000000)⟩, ⟨149, true, (68779/200000)⟩, ⟨356, true, (410643/1000000)⟩, ⟨349, true, (37939/100000)⟩, ⟨129, true, (172469/500000)⟩, ⟨249, true, (8212/15625)⟩, ⟨123, true, (321667/1000000)⟩, ⟨48, true, (50713/125000)⟩, ⟨13, true, (27913/100000)⟩, ⟨25, true, (369659/1000000)⟩, ⟨58, true, (712247/1000000)⟩, ⟨35, true, (712247/1000000)⟩, ⟨157, false, (238837/1000000)⟩, ⟨67, true, (104981/1000000)⟩, ⟨368, true, (52149/500000)⟩, ⟨78, false, (298923/500000)⟩, ⟨37, false, (152589/250000)⟩, ⟨236, true, (135667/1000000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨356, false, (114927/200000)⟩, ⟨567, true, (1569/15625)⟩, ⟨134, false, (169737/250000)⟩, ⟨235, true, (490423/1000000)⟩, ⟨279, true, (210863/1000000)⟩, ⟨358, true, (114713/1000000)⟩, ⟨139, true, (297251/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨158, false, (161168708369/200000000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171371/200000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (22637814829/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨345, true, (28629/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 20, 23, 25, 26, 27, 29, 30, 35, 38, 45, 50, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [9, 63, 70, 64, 42], ⟨138, true, (15279/100000)⟩⟩, ⟨.polynomial 52, [64, 29, 7, 0, 25], ⟨389, true, (63047/500000)⟩⟩, ⟨.polynomial 8, [71, 56, 10, 57, 33], ⟨247, true, (113163/500000)⟩⟩, ⟨.polynomial 9, [67, 57, 9, 58, 34], ⟨347, true, (195729/1000000)⟩⟩, ⟨.polynomial 53, [16, 31, 17, 29, 51], ⟨258, true, (91429/200000)⟩⟩, ⟨.polynomial 11, [19, 58, 8, 65, 39], ⟨59, true, (57989/500000)⟩⟩, ⟨.polynomial 54, [20, 29, 7, 67, 28], ⟨57, true, (74749/500000)⟩⟩, ⟨.polynomial 14, [18, 11, 79, 71, 40], ⟨14, true, (3344/15625)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (3344/15625)⟩, ⟨57, true, (74749/500000)⟩, ⟨59, true, (57989/500000)⟩, ⟨258, true, (91429/200000)⟩, ⟨347, true, (195729/1000000)⟩, ⟨247, true, (113163/500000)⟩, ⟨389, true, (63047/500000)⟩, ⟨138, true, (15279/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 17, [17, 12, 15, 72, 46], ⟨139, true, (385859/1000000)⟩⟩, ⟨.polynomial 18, [9, 65, 22, 72, 53], ⟨358, true, (23621/200000)⟩⟩, ⟨.polynomial 55, [17, 62, 36, 63, 39], ⟨259, true, (200111/1000000)⟩⟩, ⟨.polynomial 56, [20, 24, 10, 23, 81, 14, 58], ⟨128, true, (346187/1000000)⟩⟩, ⟨.polynomial 57, [71, 25, 29, 15, 11, 13, 59], ⟨168, true, (23869/200000)⟩⟩, ⟨.polynomial 58, [17, 15, 4, 87, 19, 86, 37], ⟨69, true, (19123/125000)⟩⟩, ⟨.polynomial 59, [78, 80, 18, 34, 20, 81, 47], ⟨246, true, (193649/1000000)⟩⟩, ⟨.polynomial 22, [77, 81, 68, 35, 75, 82, 48], ⟨256, true, (132169/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (132169/1000000)⟩, ⟨246, true, (193649/1000000)⟩, ⟨69, true, (19123/125000)⟩, ⟨168, true, (23869/200000)⟩, ⟨128, true, (346187/1000000)⟩, ⟨259, true, (200111/1000000)⟩, ⟨358, true, (23621/200000)⟩, ⟨139, true, (385859/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [69, 86, 7, 11, 76, 4, 50], ⟨289, true, (328677/1000000)⟩⟩, ⟨.polynomial 61, [9, 83, 90, 25, 91, 24, 66], ⟨146, true, (202333/1000000)⟩⟩, ⟨.polynomial 23, [92, 1, 89, 26, 28, 84, 67], ⟨468, true, (117531/500000)⟩⟩, ⟨.polynomial 24, [44, 74, 80, 88, 87, 83, 51], ⟨237, true, (167643/500000)⟩⟩, ⟨.polynomial 25, [88, 24, 72, 89, 9, 75, 52], ⟨279, true, (115093/500000)⟩⟩, ⟨.polynomial 26, [26, 76, 44, 85, 82, 3, 53], ⟨367, true, (253897/1000000)⟩⟩, ⟨.polynomial 27, [36, 77, 25, 18, 33, 79, 56], ⟨47, true, (134731/1000000)⟩⟩, ⟨.polynomial 62, [32, 75, 14, 91, 30, 84, 38], ⟨239, true, (81963/200000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (81963/200000)⟩, ⟨47, true, (134731/1000000)⟩, ⟨367, true, (253897/1000000)⟩, ⟨279, true, (115093/500000)⟩, ⟨237, true, (167643/500000)⟩, ⟨468, true, (117531/500000)⟩, ⟨146, true, (202333/1000000)⟩, ⟨289, true, (328677/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [93, 76, 28, 92, 31, 81, 61], ⟨157, true, (150917/1000000)⟩⟩, ⟨.polynomial 63, [44, 41, 3], ⟨36, false, (125739/500000)⟩⟩, ⟨.polynomial 63, [28, 42, 4], ⟨37, true, (453967/1000000)⟩⟩, ⟨.polynomial 30, [4, 20, 84], ⟨45, true, (377229/1000000)⟩⟩, ⟨.polynomial 31, [102, 99, 9], ⟨48, true, (210531/500000)⟩⟩, ⟨.polynomial 64, [102, 100, 16], ⟨18, true, (61069/200000)⟩⟩, ⟨.polynomial 32, [10, 98, 91], ⟨235, true, (260643/500000)⟩⟩, ⟨.polynomial 33, [28, 10, 85], ⟨249, true, (68689/125000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (68689/125000)⟩, ⟨235, true, (260643/500000)⟩, ⟨18, true, (61069/200000)⟩, ⟨48, true, (210531/500000)⟩, ⟨45, true, (377229/1000000)⟩, ⟨37, true, (453967/1000000)⟩, ⟨36, false, (125739/500000)⟩, ⟨157, true, (150917/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [28, 90, 86], ⟨349, true, (381729/1000000)⟩⟩, ⟨.polynomial 65, [94, 11, 56], ⟨356, true, (447313/1000000)⟩⟩, ⟨.polynomial 36, [91, 89, 9], ⟨145, true, (336917/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨134, false, (663083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [87, 21, 110, 111, 108, 43, 40], ⟨169, true, (170467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 103, 23, 112, 30, 105, 89], ⟨567, true, (5177/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 4, 39, 40, 9, 101, 94], ⟨468, true, (264261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [86, 5, 40, 41, 52, 29], ⟨568, true, (393143/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (393143/1000000)⟩, ⟨468, true, (264261/1000000)⟩, ⟨567, true, (5177/50000)⟩, ⟨169, true, (170467/1000000)⟩, ⟨134, false, (663083/1000000)⟩, ⟨145, true, (336917/1000000)⟩, ⟨356, true, (447313/1000000)⟩, ⟨349, true, (381729/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨568, true, (393143/1000000)⟩, ⟨468, true, (264261/1000000)⟩, ⟨567, true, (5177/50000)⟩, ⟨169, true, (170467/1000000)⟩, ⟨134, false, (663083/1000000)⟩, ⟨349, true, (381729/1000000)⟩, ⟨249, true, (68689/125000)⟩, ⟨235, true, (260643/500000)⟩, ⟨18, true, (61069/200000)⟩, ⟨48, true, (210531/500000)⟩, ⟨45, true, (377229/1000000)⟩, ⟨37, true, (453967/1000000)⟩, ⟨36, false, (125739/500000)⟩, ⟨157, true, (150917/1000000)⟩, ⟨239, true, (81963/200000)⟩, ⟨47, true, (134731/1000000)⟩, ⟨367, true, (253897/1000000)⟩, ⟨279, true, (115093/500000)⟩, ⟨256, true, (132169/1000000)⟩, ⟨168, true, (23869/200000)⟩, ⟨358, true, (23621/200000)⟩, ⟨139, true, (385859/1000000)⟩, ⟨57, true, (74749/500000)⟩, ⟨59, true, (57989/500000)⟩, ⟨347, true, (195729/1000000)⟩, ⟨247, true, (113163/500000)⟩, ⟨389, true, (63047/500000)⟩, ⟨138, true, (15279/100000)⟩, ⟨38, true, (56413/500000)⟩, ⟨36, true, (95089/1000000)⟩, ⟨149, true, (68779/200000)⟩, ⟨129, true, (172469/500000)⟩, ⟨58, true, (712247/1000000)⟩, ⟨35, true, (712247/1000000)⟩, ⟨67, true, (104981/1000000)⟩, ⟨78, false, (298923/500000)⟩, ⟨37, false, (152589/250000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨158, false, (161168708369/200000000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171371/200000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨345, true, (28629/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 30, 31, 33, 34, 36, 37, 38, 39, 40, 42, 44, 47, 53, 54, 56, 58, 59, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 70, 22, 11, 9, 71, 65], ⟨478, true, (64303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [37, 17, 35, 30, 29, 36], ⟨68, false, (113459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [55, 3, 81, 84, 12, 34], ⟨56, true, (155953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [56, 4, 82, 85, 59, 76, 23], ⟨356, false, (574149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [56, 4, 83, 1, 37, 32], ⟨36, true, (96779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 5, 84, 2, 89, 12, 83], ⟨236, true, (6949/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [55, 74, 81, 0, 31, 30, 70], ⟨467, true, (33527/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 75, 82, 1, 13, 12, 37], ⟨469, true, (386291/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (386291/1000000)⟩, ⟨467, true, (33527/250000)⟩, ⟨236, true, (6949/50000)⟩, ⟨36, true, (96779/1000000)⟩, ⟨356, false, (574149/1000000)⟩, ⟨56, true, (155953/1000000)⟩, ⟨68, false, (113459/500000)⟩, ⟨478, true, (64303/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 74, 84, 33, 39, 38, 70], ⟨179, true, (84621/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [54, 12, 83, 84, 87, 36, 35], ⟨368, true, (13609/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 12, 26, 80, 66, 22], ⟨37, false, (24171/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 13, 27, 81, 44, 8], ⟨57, true, (30741/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [8, 14, 28, 82, 40, 64, 10], ⟨78, false, (146531/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 26, 77, 79, 95, 10, 94], ⟨67, true, (106177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 27, 78, 80, 15, 14, 33], ⟨678, true, (225879/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [55, 6, 78, 79, 92, 21], ⟨247, true, (115669/500000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (115669/500000)⟩, ⟨678, true, (225879/1000000)⟩, ⟨67, true, (106177/1000000)⟩, ⟨78, false, (146531/250000)⟩, ⟨57, true, (30741/200000)⟩, ⟨37, false, (24171/40000)⟩, ⟨368, true, (13609/125000)⟩, ⟨179, true, (84621/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [56, 7, 79, 80, 88, 21], ⟨347, true, (98109/500000)⟩⟩, ⟨.polynomial 41, [3, 19], ⟨35, true, (716567/1000000)⟩⟩, ⟨.polynomial 42, [4, 20], ⟨58, true, (716567/1000000)⟩⟩, ⟨.polynomial 43, [102, 16, 37], ⟨25, true, (190561/500000)⟩⟩, ⟨.polynomial 44, [15, 101, 88], ⟨13, true, (282779/1000000)⟩⟩, ⟨.polynomial 45, [36, 9, 87], ⟨45, true, (95359/250000)⟩⟩, ⟨.polynomial 46, [104, 101, 23], ⟨48, true, (450261/1000000)⟩⟩, ⟨.polynomial 47, [17, 98, 91], ⟨123, true, (16249/50000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (16249/50000)⟩, ⟨48, true, (450261/1000000)⟩, ⟨45, true, (95359/250000)⟩, ⟨13, true, (282779/1000000)⟩, ⟨25, true, (190561/500000)⟩, ⟨58, true, (716567/1000000)⟩, ⟨35, true, (716567/1000000)⟩, ⟨347, true, (98109/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [8, 41, 87], ⟨249, true, (138631/250000)⟩⟩, ⟨.polynomial 49, [100, 99, 28], ⟨129, true, (356467/1000000)⟩⟩, ⟨.polynomial 0, [9, 93, 89], ⟨349, true, (191109/500000)⟩⟩, ⟨.polynomial 50, [97, 43, 29], ⟨356, true, (450437/1000000)⟩⟩, ⟨.polynomial 66, [94, 21, 30], ⟨456, true, (41331/125000)⟩⟩, ⟨.polynomial 2, [93, 92, 20], ⟨149, true, (177621/500000)⟩⟩, ⟨.polynomial 3, [12, 110, 9, 53, 85], ⟨15, true, (60689/500000)⟩⟩, ⟨.polynomial 4, [9, 110, 113, 12, 84], ⟨56, true, (78587/500000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (78587/500000)⟩, ⟨15, true, (60689/500000)⟩, ⟨149, true, (177621/500000)⟩, ⟨456, true, (41331/125000)⟩, ⟨356, true, (450437/1000000)⟩, ⟨349, true, (191109/500000)⟩, ⟨129, true, (356467/1000000)⟩, ⟨249, true, (138631/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨56, true, (78587/500000)⟩, ⟨15, true, (60689/500000)⟩, ⟨149, true, (177621/500000)⟩, ⟨456, true, (41331/125000)⟩, ⟨356, true, (450437/1000000)⟩, ⟨349, true, (191109/500000)⟩, ⟨129, true, (356467/1000000)⟩, ⟨249, true, (138631/250000)⟩, ⟨123, true, (16249/50000)⟩, ⟨48, true, (450261/1000000)⟩, ⟨13, true, (282779/1000000)⟩, ⟨25, true, (190561/500000)⟩, ⟨58, true, (716567/1000000)⟩, ⟨35, true, (716567/1000000)⟩, ⟨678, true, (225879/1000000)⟩, ⟨67, true, (106177/1000000)⟩, ⟨78, false, (146531/250000)⟩, ⟨37, false, (24171/40000)⟩, ⟨368, true, (13609/125000)⟩, ⟨469, true, (386291/1000000)⟩, ⟨236, true, (6949/50000)⟩, ⟨356, false, (574149/1000000)⟩, ⟨478, true, (64303/500000)⟩, ⟨567, true, (5177/50000)⟩, ⟨134, false, (663083/1000000)⟩, ⟨235, true, (260643/500000)⟩, ⟨18, true, (61069/200000)⟩, ⟨239, true, (81963/200000)⟩, ⟨279, true, (115093/500000)⟩, ⟨358, true, (23621/200000)⟩, ⟨139, true, (385859/1000000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨158, false, (161168708369/200000000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171371/200000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 21, 22, 24, 26, 28, 31, 34, 36, 39, 40, 46, 49, 52, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [77, 29, 13, 71, 44], ⟨38, true, (56939/500000)⟩⟩, ⟨.polynomial 7, [9, 66, 72, 67, 46], ⟨138, true, (153367/1000000)⟩⟩, ⟨.polynomial 52, [67, 32, 7, 0, 26], ⟨389, true, (71261/500000)⟩⟩, ⟨.polynomial 8, [73, 60, 10, 61, 37], ⟨247, true, (232387/1000000)⟩⟩, ⟨.polynomial 9, [70, 61, 9, 62, 38], ⟨347, true, (196321/1000000)⟩⟩, ⟨.polynomial 11, [18, 61, 6, 68, 42], ⟨59, true, (23459/200000)⟩⟩, ⟨.polynomial 54, [19, 29, 6, 70, 27], ⟨57, true, (77341/500000)⟩⟩, ⟨.polynomial 67, [0, 36, 19, 71, 57], ⟨578, true, (49547/500000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (49547/500000)⟩, ⟨57, true, (77341/500000)⟩, ⟨59, true, (23459/200000)⟩, ⟨347, true, (196321/1000000)⟩, ⟨247, true, (232387/1000000)⟩, ⟨389, true, (71261/500000)⟩, ⟨138, true, (153367/1000000)⟩, ⟨38, true, (56939/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [18, 10, 81, 74, 44], ⟨14, true, (44097/200000)⟩⟩, ⟨.polynomial 17, [17, 11, 15, 75, 50], ⟨139, true, (200099/500000)⟩⟩, ⟨.polynomial 68, [10, 28, 82, 14, 41], ⟨36, true, (19507/200000)⟩⟩, ⟨.polynomial 18, [10, 70, 23, 76, 58], ⟨358, true, (59437/500000)⟩⟩, ⟨.polynomial 55, [18, 67, 40, 68, 44], ⟨259, true, (211219/1000000)⟩⟩, ⟨.polynomial 69, [84, 7, 10, 24, 40, 25, 63], ⟨289, true, (418841/1000000)⟩⟩, ⟨.polynomial 57, [76, 26, 32, 15, 12, 14, 64], ⟨168, true, (7583/62500)⟩⟩, ⟨.polynomial 58, [17, 4, 5, 90, 20, 89, 39], ⟨69, true, (16199/100000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (16199/100000)⟩, ⟨168, true, (7583/62500)⟩, ⟨289, true, (418841/1000000)⟩, ⟨259, true, (211219/1000000)⟩, ⟨358, true, (59437/500000)⟩, ⟨36, true, (19507/200000)⟩, ⟨139, true, (200099/500000)⟩, ⟨14, true, (44097/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [82, 83, 18, 36, 21, 84, 52], ⟨246, true, (197967/1000000)⟩⟩, ⟨.polynomial 61, [8, 84, 91, 24, 92, 23, 69], ⟨146, true, (211093/1000000)⟩⟩, ⟨.polynomial 23, [93, 4, 90, 25, 27, 85, 70], ⟨468, true, (132799/500000)⟩⟩, ⟨.polynomial 24, [44, 77, 83, 89, 88, 85, 54], ⟨237, true, (341747/1000000)⟩⟩, ⟨.polynomial 25, [89, 22, 75, 90, 7, 78, 55], ⟨279, true, (117443/500000)⟩⟩, ⟨.polynomial 26, [25, 79, 44, 87, 85, 3, 56], ⟨367, true, (4187/15625)⟩⟩, ⟨.polynomial 70, [23, 44, 48, 82, 34, 80, 55], ⟨47, true, (68653/500000)⟩⟩, ⟨.polynomial 28, [93, 78, 25, 92, 29, 83, 63], ⟨157, true, (153691/1000000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (153691/1000000)⟩, ⟨47, true, (68653/500000)⟩, ⟨367, true, (4187/15625)⟩, ⟨279, true, (117443/500000)⟩, ⟨237, true, (341747/1000000)⟩, ⟨468, true, (132799/500000)⟩, ⟨146, true, (211093/1000000)⟩, ⟨246, true, (197967/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [41, 39, 2], ⟨36, false, (23013/100000)⟩⟩, ⟨.polynomial 63, [14, 40, 3], ⟨37, true, (1474/3125)⟩⟩, ⟨.polynomial 30, [3, 19, 86], ⟨45, true, (96247/250000)⟩⟩, ⟨.polynomial 31, [102, 99, 8], ⟨48, true, (225799/500000)⟩⟩, ⟨.polynomial 64, [102, 100, 13], ⟨18, true, (4802/15625)⟩⟩, ⟨.polynomial 32, [9, 98, 93], ⟨235, true, (527747/1000000)⟩⟩, ⟨.polynomial 33, [26, 9, 87], ⟨249, true, (560273/1000000)⟩⟩, ⟨.polynomial 35, [26, 92, 88], ⟨349, true, (382321/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (382321/1000000)⟩, ⟨249, true, (560273/1000000)⟩, ⟨235, true, (527747/1000000)⟩, ⟨18, true, (4802/15625)⟩, ⟨48, true, (225799/500000)⟩, ⟨45, true, (96247/250000)⟩, ⟨37, true, (1474/3125)⟩, ⟨36, false, (23013/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [96, 10, 55], ⟨356, true, (116127/250000)⟩⟩, ⟨.polynomial 36, [93, 91, 9], ⟨145, true, (339691/1000000)⟩⟩, ⟨.polynomial 71, [57, 26, 48], ⟨568, true, (428513/1000000)⟩⟩, ⟨.polynomial 72, [54, 69], ⟨146, true, (218519/1000000)⟩⟩, ⟨.polynomial 73, [39, 57], ⟨345, true, (72537/500000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (660309/1000000)⟩⟩, ⟨.polynomial 74, [1], ⟨135, false, (427463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [93, 22, 114, 115, 112, 45, 41], ⟨169, true, (21749/125000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (21749/125000)⟩, ⟨135, false, (427463/500000)⟩, ⟨134, false, (660309/1000000)⟩, ⟨345, true, (72537/500000)⟩, ⟨146, true, (218519/1000000)⟩, ⟨568, true, (428513/1000000)⟩, ⟨145, true, (339691/1000000)⟩, ⟨356, true, (116127/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨169, true, (21749/125000)⟩, ⟨135, false, (427463/500000)⟩, ⟨134, false, (660309/1000000)⟩, ⟨345, true, (72537/500000)⟩, ⟨146, true, (218519/1000000)⟩, ⟨568, true, (428513/1000000)⟩, ⟨356, true, (116127/250000)⟩, ⟨349, true, (382321/1000000)⟩, ⟨249, true, (560273/1000000)⟩, ⟨235, true, (527747/1000000)⟩, ⟨18, true, (4802/15625)⟩, ⟨48, true, (225799/500000)⟩, ⟨45, true, (96247/250000)⟩, ⟨37, true, (1474/3125)⟩, ⟨36, false, (23013/100000)⟩, ⟨157, true, (153691/1000000)⟩, ⟨47, true, (68653/500000)⟩, ⟨367, true, (4187/15625)⟩, ⟨279, true, (117443/500000)⟩, ⟨69, true, (16199/100000)⟩, ⟨168, true, (7583/62500)⟩, ⟨358, true, (59437/500000)⟩, ⟨36, true, (19507/200000)⟩, ⟨139, true, (200099/500000)⟩, ⟨57, true, (77341/500000)⟩, ⟨59, true, (23459/200000)⟩, ⟨347, true, (196321/1000000)⟩, ⟨247, true, (232387/1000000)⟩, ⟨389, true, (71261/500000)⟩, ⟨138, true, (153367/1000000)⟩, ⟨38, true, (56939/500000)⟩, ⟨56, true, (78587/500000)⟩, ⟨15, true, (60689/500000)⟩, ⟨149, true, (177621/500000)⟩, ⟨129, true, (356467/1000000)⟩, ⟨58, true, (716567/1000000)⟩, ⟨35, true, (716567/1000000)⟩, ⟨678, true, (225879/1000000)⟩, ⟨67, true, (106177/1000000)⟩, ⟨78, false, (146531/250000)⟩, ⟨37, false, (24171/40000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 52, 53, 54, 55, 56, 57, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [60, 75, 19, 84, 24, 77, 63], ⟨567, true, (104507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 7, 32, 23, 12, 74, 68], ⟨468, true, (143699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [60, 74, 26, 15, 37, 23], ⟨578, true, (99233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [43, 20, 41, 25, 33, 42], ⟨68, false, (25401/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [59, 2, 84, 87, 16, 39], ⟨56, true, (78841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [60, 3, 85, 88, 63, 8, 26], ⟨356, false, (573763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 11, 86, 1, 42, 36], ⟨36, true, (4883/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 12, 87, 2, 92, 16, 86], ⟨236, true, (69837/500000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (69837/500000)⟩, ⟨36, true, (4883/50000)⟩, ⟨356, false, (573763/1000000)⟩, ⟨56, true, (78841/500000)⟩, ⟨68, false, (25401/125000)⟩, ⟨578, true, (99233/1000000)⟩, ⟨468, true, (143699/500000)⟩, ⟨567, true, (104507/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [47, 45, 88, 46, 65, 77, 36], ⟨369, false, (500267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [60, 79, 85, 1, 36, 35, 75], ⟨467, true, (135267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 80, 86, 2, 18, 17, 43], ⟨469, true, (395663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 79, 88, 38, 45, 44, 75], ⟨179, true, (17271/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 12, 87, 88, 91, 41, 40], ⟨368, true, (55889/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [7, 12, 30, 85, 71, 27], ⟨37, false, (599201/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 13, 31, 86, 50, 9], ⟨57, true, (39019/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 14, 32, 87, 45, 69, 11], ⟨78, false, (580251/1000000)⟩⟩]
def state25 : List Endpoint := [⟨78, false, (580251/1000000)⟩, ⟨57, true, (39019/250000)⟩, ⟨37, false, (599201/1000000)⟩, ⟨368, true, (55889/500000)⟩, ⟨179, true, (17271/100000)⟩, ⟨469, true, (395663/1000000)⟩, ⟨467, true, (135267/1000000)⟩, ⟨369, false, (500267/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [10, 15, 33, 88, 10], ⟨367, false, (5879/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 32, 83, 85, 15, 22, 37], ⟨678, true, (243073/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 6, 83, 84, 101, 100, 37], ⟨67, true, (1343/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [62, 7, 84, 85, 97, 27], ⟨247, true, (233591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [63, 8, 85, 86, 94, 27], ⟨347, true, (98171/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [64, 9, 86, 87, 94, 50, 49], ⟨378, true, (116001/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [63, 4, 19, 21, 54, 104, 32], ⟨17, true, (141429/1000000)⟩⟩, ⟨.polynomial 42, [4, 22], ⟨58, true, (718797/1000000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (718797/1000000)⟩, ⟨17, true, (141429/1000000)⟩, ⟨378, true, (116001/1000000)⟩, ⟨347, true, (98171/500000)⟩, ⟨247, true, (233591/1000000)⟩, ⟨67, true, (1343/12500)⟩, ⟨678, true, (243073/1000000)⟩, ⟨367, false, (5879/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [37, 9, 96], ⟨35, true, (180189/250000)⟩⟩, ⟨.polynomial 44, [18, 107, 95], ⟨13, true, (14183/50000)⟩⟩, ⟨.polynomial 76, [19, 7, 43], ⟨37, true, (118267/250000)⟩⟩, ⟨.polynomial 45, [43, 12, 95], ⟨45, true, (193191/500000)⟩⟩, ⟨.polynomial 46, [111, 108, 26], ⟨48, true, (236699/500000)⟩⟩, ⟨.polynomial 77, [10, 109, 11], ⟨78, true, (443513/1000000)⟩⟩, ⟨.polynomial 47, [22, 106, 100], ⟨123, true, (162837/500000)⟩⟩, ⟨.polynomial 48, [11, 49, 96], ⟨249, true, (561477/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (561477/1000000)⟩, ⟨123, true, (162837/500000)⟩, ⟨78, true, (443513/1000000)⟩, ⟨48, true, (236699/500000)⟩, ⟨45, true, (193191/500000)⟩, ⟨37, true, (118267/250000)⟩, ⟨13, true, (14183/50000)⟩, ⟨35, true, (180189/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨249, true, (561477/1000000)⟩, ⟨123, true, (162837/500000)⟩, ⟨78, true, (443513/1000000)⟩, ⟨48, true, (236699/500000)⟩, ⟨45, true, (193191/500000)⟩, ⟨37, true, (118267/250000)⟩, ⟨13, true, (14183/50000)⟩, ⟨35, true, (180189/250000)⟩, ⟨58, true, (718797/1000000)⟩, ⟨17, true, (141429/1000000)⟩, ⟨378, true, (116001/1000000)⟩, ⟨347, true, (98171/500000)⟩, ⟨67, true, (1343/12500)⟩, ⟨678, true, (243073/1000000)⟩, ⟨367, false, (5879/15625)⟩, ⟨78, false, (580251/1000000)⟩, ⟨37, false, (599201/1000000)⟩, ⟨368, true, (55889/500000)⟩, ⟨179, true, (17271/100000)⟩, ⟨469, true, (395663/1000000)⟩, ⟨467, true, (135267/1000000)⟩, ⟨369, false, (500267/1000000)⟩, ⟨236, true, (69837/500000)⟩, ⟨356, false, (573763/1000000)⟩, ⟨56, true, (78841/500000)⟩, ⟨567, true, (104507/1000000)⟩, ⟨169, true, (21749/125000)⟩, ⟨135, false, (427463/500000)⟩, ⟨134, false, (660309/1000000)⟩, ⟨146, true, (218519/1000000)⟩, ⟨235, true, (527747/1000000)⟩, ⟨367, true, (4187/15625)⟩, ⟨279, true, (117443/500000)⟩, ⟨358, true, (59437/500000)⟩, ⟨139, true, (200099/500000)⟩, ⟨59, true, (23459/200000)⟩, ⟨38, true, (56939/500000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 32, 33, 34, 36, 41, 49, 50, 53, 55, 57, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [72, 71, 26], ⟨129, true, (44999/125000)⟩⟩, ⟨.polynomial 0, [12, 66, 62], ⟨349, true, (191171/500000)⟩⟩, ⟨.polynomial 50, [70, 33, 27], ⟨356, true, (18619/40000)⟩⟩, ⟨.polynomial 66, [67, 23, 28], ⟨456, true, (166387/500000)⟩⟩, ⟨.polynomial 2, [66, 65, 22], ⟨149, true, (35871/100000)⟩⟩, ⟨.polynomial 3, [12, 82, 11, 40, 58], ⟨15, true, (61217/500000)⟩⟩, ⟨.polynomial 51, [13, 82, 42, 30, 56], ⟨36, true, (98109/1000000)⟩⟩, ⟨.polynomial 4, [11, 83, 86, 15, 58], ⟨56, true, (158201/1000000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (158201/1000000)⟩, ⟨36, true, (98109/1000000)⟩, ⟨15, true, (61217/500000)⟩, ⟨149, true, (35871/100000)⟩, ⟨456, true, (166387/500000)⟩, ⟨356, true, (18619/40000)⟩, ⟨349, true, (191171/500000)⟩, ⟨129, true, (44999/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [89, 41, 15, 83, 56], ⟨38, true, (22911/200000)⟩⟩, ⟨.polynomial 7, [10, 78, 84, 79, 58], ⟨138, true, (9593/62500)⟩⟩, ⟨.polynomial 52, [79, 44, 8, 0, 38], ⟨389, true, (3631/25000)⟩⟩, ⟨.polynomial 8, [85, 72, 11, 73, 50], ⟨247, true, (233843/1000000)⟩⟩, ⟨.polynomial 9, [82, 73, 10, 74, 51], ⟨347, true, (196347/1000000)⟩⟩, ⟨.polynomial 11, [20, 73, 7, 80, 40], ⟨59, true, (2959/25000)⟩⟩, ⟨.polynomial 54, [21, 39, 6, 82, 37], ⟨57, true, (156923/1000000)⟩⟩, ⟨.polynomial 67, [0, 48, 23, 83, 69], ⟨578, true, (49893/500000)⟩⟩]
def state29 : List Endpoint := [⟨578, true, (49893/500000)⟩, ⟨57, true, (156923/1000000)⟩, ⟨59, true, (2959/25000)⟩, ⟨347, true, (196347/1000000)⟩, ⟨247, true, (233843/1000000)⟩, ⟨389, true, (3631/25000)⟩, ⟨138, true, (9593/62500)⟩, ⟨38, true, (22911/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 17, [17, 11, 15, 86, 61], ⟨139, true, (202227/500000)⟩⟩, ⟨.polynomial 78, [10, 42, 29, 14, 31], ⟨56, true, (80083/500000)⟩⟩, ⟨.polynomial 68, [0, 35, 94, 15, 55], ⟨36, true, (20231/200000)⟩⟩, ⟨.polynomial 79, [24, 44, 31, 87, 33], ⟨57, true, (157953/1000000)⟩⟩, ⟨.polynomial 18, [11, 83, 28, 89, 71], ⟨358, true, (11929/100000)⟩⟩, ⟨.polynomial 55, [20, 80, 53, 81, 59], ⟨259, true, (214181/1000000)⟩⟩, ⟨.polynomial 58, [17, 3, 5, 101, 20, 100, 50], ⟨69, true, (82883/500000)⟩⟩, ⟨.polynomial 80, [89, 25, 40, 32, 13, 35, 39], ⟨168, true, (6137/50000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (6137/50000)⟩, ⟨69, true, (82883/500000)⟩, ⟨259, true, (214181/1000000)⟩, ⟨358, true, (11929/100000)⟩, ⟨57, true, (157953/1000000)⟩, ⟨36, true, (20231/200000)⟩, ⟨56, true, (80083/500000)⟩, ⟨139, true, (202227/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [94, 95, 19, 46, 22, 96, 65], ⟨246, true, (199043/1000000)⟩⟩, ⟨.polynomial 81, [85, 6, 102, 22, 11, 91, 46], ⟨15, true, (6367/50000)⟩⟩, ⟨.polynomial 24, [56, 88, 94, 100, 99, 96, 66], ⟨237, true, (343099/1000000)⟩⟩, ⟨.polynomial 25, [100, 22, 86, 101, 5, 89, 67], ⟨279, true, (29529/125000)⟩⟩, ⟨.polynomial 26, [25, 90, 53, 98, 96, 57, 68], ⟨367, true, (273879/1000000)⟩⟩, ⟨.polynomial 28, [103, 88, 24, 102, 28, 93, 73], ⟨157, true, (154539/1000000)⟩⟩, ⟨.polynomial 82, [11, 12, 27], ⟨35, true, (181699/250000)⟩⟩, ⟨.polynomial 83, [12, 109, 97], ⟨13, true, (57431/200000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (57431/200000)⟩, ⟨35, true, (181699/250000)⟩, ⟨157, true, (154539/1000000)⟩, ⟨367, true, (273879/1000000)⟩, ⟨279, true, (29529/125000)⟩, ⟨237, true, (343099/1000000)⟩, ⟨15, true, (6367/50000)⟩, ⟨246, true, (199043/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨13, true, (57431/200000)⟩, ⟨35, true, (181699/250000)⟩, ⟨157, true, (154539/1000000)⟩, ⟨367, true, (273879/1000000)⟩, ⟨279, true, (29529/125000)⟩, ⟨237, true, (343099/1000000)⟩, ⟨15, true, (6367/50000)⟩, ⟨246, true, (199043/1000000)⟩, ⟨168, true, (6137/50000)⟩, ⟨69, true, (82883/500000)⟩, ⟨358, true, (11929/100000)⟩, ⟨57, true, (157953/1000000)⟩, ⟨36, true, (20231/200000)⟩, ⟨56, true, (80083/500000)⟩, ⟨139, true, (202227/500000)⟩, ⟨578, true, (49893/500000)⟩, ⟨347, true, (196347/1000000)⟩, ⟨247, true, (233843/1000000)⟩, ⟨389, true, (3631/25000)⟩, ⟨138, true, (9593/62500)⟩, ⟨38, true, (22911/200000)⟩, ⟨149, true, (35871/100000)⟩, ⟨456, true, (166387/500000)⟩, ⟨129, true, (44999/125000)⟩, ⟨48, true, (236699/500000)⟩, ⟨58, true, (718797/1000000)⟩, ⟨378, true, (116001/1000000)⟩, ⟨67, true, (1343/12500)⟩, ⟨678, true, (243073/1000000)⟩, ⟨78, false, (580251/1000000)⟩, ⟨37, false, (599201/1000000)⟩, ⟨469, true, (395663/1000000)⟩, ⟨356, false, (573763/1000000)⟩, ⟨567, true, (104507/1000000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 27, 28, 31, 35, 40, 42, 44, 45, 47, 48, 51, 55, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [30, 27, 3], ⟨36, false, (108941/500000)⟩⟩, ⟨.polynomial 63, [13, 28, 4], ⟨37, true, (241237/500000)⟩⟩, ⟨.polynomial 32, [7, 72, 67], ⟨235, true, (529099/1000000)⟩⟩, ⟨.polynomial 33, [20, 7, 61], ⟨249, true, (22523/40000)⟩⟩, ⟨.polynomial 35, [20, 66, 62], ⟨349, true, (382347/1000000)⟩⟩, ⟨.polynomial 65, [70, 8, 38], ⟨356, true, (235693/500000)⟩⟩, ⟨.polynomial 65, [38, 9, 39], ⟨357, false, (195377/1000000)⟩⟩, ⟨.polynomial 36, [68, 66, 9], ⟨145, true, (340539/1000000)⟩⟩]
def state32 : List Endpoint := [⟨145, true, (340539/1000000)⟩, ⟨357, false, (195377/1000000)⟩, ⟨356, true, (235693/500000)⟩, ⟨349, true, (382347/1000000)⟩, ⟨249, true, (22523/40000)⟩, ⟨235, true, (529099/1000000)⟩, ⟨37, true, (241237/500000)⟩, ⟨36, false, (108941/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [41, 23, 36], ⟨568, true, (223683/500000)⟩⟩, ⟨.polynomial 72, [40, 45], ⟨146, true, (223821/1000000)⟩⟩, ⟨.polynomial 73, [32, 42], ⟨345, true, (146133/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (659461/1000000)⟩⟩, ⟨.polynomial 74, [1], ⟨135, false, (853867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [68, 20, 89, 90, 87, 36, 34], ⟨169, true, (175069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 82, 23, 91, 25, 84, 70], ⟨567, true, (105117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 9, 28, 27, 39, 81, 75], ⟨468, true, (30227/100000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (30227/100000)⟩, ⟨567, true, (105117/1000000)⟩, ⟨169, true, (175069/1000000)⟩, ⟨135, false, (853867/1000000)⟩, ⟨134, false, (659461/1000000)⟩, ⟨345, true, (146133/1000000)⟩, ⟨146, true, (223821/1000000)⟩, ⟨568, true, (223683/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [67, 81, 27, 14, 41, 26], ⟨578, true, (20001/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [47, 20, 44, 29, 37, 46], ⟨68, false, (47613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 9, 91, 31, 96, 15, 90], ⟨236, true, (139819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [48, 47, 92, 46, 70, 12, 29], ⟨356, false, (570093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [49, 48, 93, 47, 50, 46], ⟨367, false, (370737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [50, 49, 94, 48, 71, 83, 39], ⟨369, false, (247221/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [66, 85, 91, 3, 39, 38, 81], ⟨467, true, (5421/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 86, 92, 4, 19, 18, 44], ⟨469, true, (24901/62500)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (24901/62500)⟩, ⟨467, true, (5421/40000)⟩, ⟨369, false, (247221/500000)⟩, ⟨367, false, (370737/1000000)⟩, ⟨356, false, (570093/1000000)⟩, ⟨236, true, (139819/1000000)⟩, ⟨68, false, (47613/250000)⟩, ⟨578, true, (20001/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [67, 85, 94, 41, 47, 45, 81], ⟨179, true, (173771/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [65, 11, 93, 94, 97, 44, 43], ⟨368, true, (112263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 11, 29, 91, 77, 25], ⟨37, false, (594627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 12, 30, 92, 28, 40], ⟨57, true, (80069/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 13, 31, 93, 28, 34, 103], ⟨17, true, (9081/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 14, 32, 94, 49, 76, 11], ⟨78, false, (115031/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [67, 32, 89, 91, 14, 21, 38], ⟨678, true, (126567/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 6, 89, 90, 107, 106, 40], ⟨67, true, (108231/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (108231/1000000)⟩, ⟨678, true, (126567/500000)⟩, ⟨78, false, (115031/200000)⟩, ⟨17, true, (9081/62500)⟩, ⟨57, true, (80069/500000)⟩, ⟨37, false, (594627/1000000)⟩, ⟨368, true, (112263/1000000)⟩, ⟨179, true, (173771/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [68, 7, 90, 91, 103, 28], ⟨247, true, (234177/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [69, 8, 91, 92, 100, 28], ⟨347, true, (49087/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [70, 9, 92, 93, 100, 53, 52], ⟨378, true, (23319/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,8, false⟩, [69, 4, 18, 20, 69], ⟨578, false, (123341/500000)⟩⟩, ⟨.polynomial 42, [4, 21], ⟨58, true, (360099/500000)⟩⟩, ⟨.polynomial 75, [35, 9, 102], ⟨35, true, (183903/250000)⟩⟩, ⟨.polynomial 76, [50, 6, 41], ⟨37, true, (96653/200000)⟩⟩, ⟨.polynomial 46, [115, 112, 23], ⟨48, true, (48827/100000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (48827/100000)⟩, ⟨37, true, (96653/200000)⟩, ⟨35, true, (183903/250000)⟩, ⟨58, true, (360099/500000)⟩, ⟨578, false, (123341/500000)⟩, ⟨378, true, (23319/200000)⟩, ⟨347, true, (49087/250000)⟩, ⟨247, true, (234177/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨48, true, (48827/100000)⟩, ⟨37, true, (96653/200000)⟩, ⟨35, true, (183903/250000)⟩, ⟨58, true, (360099/500000)⟩, ⟨578, false, (123341/500000)⟩, ⟨378, true, (23319/200000)⟩, ⟨347, true, (49087/250000)⟩, ⟨247, true, (234177/1000000)⟩, ⟨67, true, (108231/1000000)⟩, ⟨678, true, (126567/500000)⟩, ⟨78, false, (115031/200000)⟩, ⟨17, true, (9081/62500)⟩, ⟨37, false, (594627/1000000)⟩, ⟨368, true, (112263/1000000)⟩, ⟨179, true, (173771/1000000)⟩, ⟨469, true, (24901/62500)⟩, ⟨467, true, (5421/40000)⟩, ⟨369, false, (247221/500000)⟩, ⟨367, false, (370737/1000000)⟩, ⟨356, false, (570093/1000000)⟩, ⟨236, true, (139819/1000000)⟩, ⟨567, true, (105117/1000000)⟩, ⟨169, true, (175069/1000000)⟩, ⟨135, false, (853867/1000000)⟩, ⟨134, false, (659461/1000000)⟩, ⟨146, true, (223821/1000000)⟩, ⟨235, true, (529099/1000000)⟩, ⟨13, true, (57431/200000)⟩, ⟨367, true, (273879/1000000)⟩, ⟨279, true, (29529/125000)⟩, ⟨237, true, (343099/1000000)⟩, ⟨15, true, (6367/50000)⟩, ⟨358, true, (11929/100000)⟩, ⟨36, true, (20231/200000)⟩, ⟨139, true, (202227/500000)⟩, ⟨568, false, (604933/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 30, 37, 40, 43, 44, 45, 46, 50, 52, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 77, [8, 74, 9], ⟨78, true, (90873/200000)⟩⟩, ⟨.polynomial 47, [21, 71, 65], ⟨123, true, (325819/1000000)⟩⟩, ⟨.polynomial 48, [9, 31, 61], ⟨249, true, (563409/1000000)⟩⟩, ⟨.polynomial 49, [73, 72, 25], ⟨129, true, (361069/1000000)⟩⟩, ⟨.polynomial 0, [10, 67, 63], ⟨349, true, (95587/250000)⟩⟩, ⟨.polynomial 50, [71, 33, 26], ⟨356, true, (117999/250000)⟩⟩, ⟨.polynomial 66, [68, 22, 27], ⟨456, true, (166821/500000)⟩⟩, ⟨.polynomial 2, [67, 66, 21], ⟨149, true, (359771/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (359771/1000000)⟩, ⟨456, true, (166821/500000)⟩, ⟨356, true, (117999/250000)⟩, ⟨349, true, (95587/250000)⟩, ⟨129, true, (361069/1000000)⟩, ⟨249, true, (563409/1000000)⟩, ⟨123, true, (325819/1000000)⟩, ⟨78, true, (90873/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [87, 40, 10, 81, 54], ⟨38, true, (58319/500000)⟩⟩, ⟨.polynomial 7, [7, 76, 82, 77, 56], ⟨138, true, (153513/1000000)⟩⟩, ⟨.polynomial 52, [77, 44, 5, 0, 34], ⟨389, true, (73021/500000)⟩⟩, ⟨.polynomial 8, [83, 70, 8, 71, 48], ⟨247, true, (234247/1000000)⟩⟩, ⟨.polynomial 11, [14, 70, 43, 77, 35], ⟨59, true, (1902/15625)⟩⟩, ⟨.polynomial 17, [11, 5, 9, 81, 56], ⟨139, true, (202863/500000)⟩⟩, ⟨.polynomial 78, [47, 35, 22, 8, 32], ⟨56, true, (166473/1000000)⟩⟩, ⟨.polynomial 68, [0, 28, 89, 9, 50], ⟨36, true, (3233/31250)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (3233/31250)⟩, ⟨56, true, (166473/1000000)⟩, ⟨139, true, (202863/500000)⟩, ⟨59, true, (1902/15625)⟩, ⟨247, true, (234247/1000000)⟩, ⟨389, true, (73021/500000)⟩, ⟨138, true, (153513/1000000)⟩, ⟨38, true, (58319/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 79, [17, 37, 24, 82, 34], ⟨57, true, (41043/250000)⟩⟩, ⟨.polynomial 84, [0, 22, 16, 83, 29], ⟨578, true, (103253/1000000)⟩⟩, ⟨.polynomial 18, [9, 79, 21, 85, 67], ⟨358, true, (119789/1000000)⟩⟩, ⟨.polynomial 55, [15, 76, 48, 77, 55], ⟨259, true, (215053/1000000)⟩⟩, ⟨.polynomial 58, [12, 4, 6, 97, 15, 96, 44], ⟨69, true, (83789/500000)⟩⟩, ⟨.polynomial 80, [85, 20, 34, 32, 11, 29, 33], ⟨168, true, (25287/200000)⟩⟩, ⟨.polynomial 59, [90, 91, 14, 42, 17, 92, 61], ⟨246, true, (99667/500000)⟩⟩, ⟨.polynomial 81, [81, 7, 98, 17, 10, 87, 40], ⟨15, true, (131133/1000000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (131133/1000000)⟩, ⟨246, true, (99667/500000)⟩, ⟨168, true, (25287/200000)⟩, ⟨69, true, (83789/500000)⟩, ⟨259, true, (215053/1000000)⟩, ⟨358, true, (119789/1000000)⟩, ⟨578, true, (103253/1000000)⟩, ⟨57, true, (41043/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 85, [96, 87, 16, 54, 20, 30, 66], ⟨137, true, (16039/50000)⟩⟩, ⟨.polynomial 24, [51, 85, 91, 97, 96, 93, 63], ⟨237, true, (171691/500000)⟩⟩, ⟨.polynomial 25, [97, 18, 83, 98, 6, 86, 64], ⟨279, true, (59159/250000)⟩⟩, ⟨.polynomial 26, [21, 87, 48, 95, 93, 52, 65], ⟨367, true, (277117/1000000)⟩⟩, ⟨.polynomial 27, [30, 88, 4, 34, 55, 90, 51], ⟨47, true, (2831/20000)⟩⟩, ⟨.polynomial 28, [101, 86, 21, 100, 25, 91, 71], ⟨157, true, (77399/500000)⟩⟩, ⟨.polynomial 82, [14, 15, 24], ⟨35, true, (29677/40000)⟩⟩, ⟨.polynomial 83, [15, 107, 95], ⟨13, true, (18091/62500)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (18091/62500)⟩, ⟨35, true, (29677/40000)⟩, ⟨157, true, (77399/500000)⟩, ⟨47, true, (2831/20000)⟩, ⟨367, true, (277117/1000000)⟩, ⟨279, true, (59159/250000)⟩, ⟨237, true, (171691/500000)⟩, ⟨137, true, (16039/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [44, 40, 4], ⟨36, false, (209279/1000000)⟩⟩, ⟨.polynomial 63, [17, 41, 5], ⟨37, true, (122201/250000)⟩⟩, ⟨.polynomial 86, [17, 33, 16], ⟨58, true, (72179/100000)⟩⟩, ⟨.polynomial 64, [111, 109, 13], ⟨18, true, (62487/200000)⟩⟩, ⟨.polynomial 32, [10, 107, 102], ⟨235, true, (264691/500000)⟩⟩, ⟨.polynomial 33, [25, 10, 96], ⟨249, true, (563883/1000000)⟩⟩, ⟨.polynomial 87, [104, 13, 8], ⟨135, true, (284289/500000)⟩⟩, ⟨.polynomial 65, [105, 11, 60], ⟨356, true, (237617/500000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (237617/500000)⟩, ⟨135, true, (284289/500000)⟩, ⟨249, true, (563883/1000000)⟩, ⟨235, true, (264691/500000)⟩, ⟨18, true, (62487/200000)⟩, ⟨58, true, (72179/100000)⟩, ⟨37, true, (122201/250000)⟩, ⟨36, false, (209279/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨356, true, (237617/500000)⟩, ⟨135, true, (284289/500000)⟩, ⟨249, true, (563883/1000000)⟩, ⟨235, true, (264691/500000)⟩, ⟨18, true, (62487/200000)⟩, ⟨58, true, (72179/100000)⟩, ⟨37, true, (122201/250000)⟩, ⟨36, false, (209279/1000000)⟩, ⟨13, true, (18091/62500)⟩, ⟨35, true, (29677/40000)⟩, ⟨157, true, (77399/500000)⟩, ⟨47, true, (2831/20000)⟩, ⟨367, true, (277117/1000000)⟩, ⟨279, true, (59159/250000)⟩, ⟨237, true, (171691/500000)⟩, ⟨15, true, (131133/1000000)⟩, ⟨246, true, (99667/500000)⟩, ⟨168, true, (25287/200000)⟩, ⟨69, true, (83789/500000)⟩, ⟨358, true, (119789/1000000)⟩, ⟨578, true, (103253/1000000)⟩, ⟨57, true, (41043/250000)⟩, ⟨36, true, (3233/31250)⟩, ⟨56, true, (166473/1000000)⟩, ⟨139, true, (202863/500000)⟩, ⟨247, true, (234247/1000000)⟩, ⟨389, true, (73021/500000)⟩, ⟨138, true, (153513/1000000)⟩, ⟨38, true, (58319/500000)⟩, ⟨149, true, (359771/1000000)⟩, ⟨456, true, (166821/500000)⟩, ⟨349, true, (95587/250000)⟩, ⟨129, true, (361069/1000000)⟩, ⟨48, true, (48827/100000)⟩, ⟨578, false, (123341/500000)⟩, ⟨378, true, (23319/200000)⟩, ⟨347, true, (49087/250000)⟩, ⟨67, true, (108231/1000000)⟩, ⟨678, true, (126567/500000)⟩, ⟨78, false, (115031/200000)⟩, ⟨37, false, (594627/1000000)⟩, ⟨469, true, (24901/62500)⟩, ⟨356, false, (570093/1000000)⟩, ⟨567, true, (105117/1000000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 40, 44, 45, 46, 48, 49, 50, 52, 55, 59, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [42, 12, 43], ⟨357, false, (187859/1000000)⟩⟩, ⟨.polynomial 36, [71, 69, 11], ⟨145, true, (170399/500000)⟩⟩, ⟨.polynomial 71, [45, 22, 40], ⟨568, true, (7211/15625)⟩⟩, ⟨.polynomial 72, [44, 48], ⟨146, true, (112689/500000)⟩⟩, ⟨.polynomial 73, [34, 46], ⟨345, true, (147711/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (329601/500000)⟩⟩, ⟨.polynomial 74, [1], ⟨135, false, (852289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [71, 23, 92, 93, 90, 39, 36], ⟨169, true, (87699/500000)⟩⟩]
def state42 : List Endpoint := [⟨169, true, (87699/500000)⟩, ⟨135, false, (852289/1000000)⟩, ⟨134, false, (329601/500000)⟩, ⟨345, true, (147711/1000000)⟩, ⟨146, true, (112689/500000)⟩, ⟨568, true, (7211/15625)⟩, ⟨145, true, (170399/500000)⟩, ⟨357, false, (187859/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 85, 26, 94, 29, 87, 73], ⟨567, true, (53139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 9, 32, 31, 42, 84, 78], ⟨468, true, (156113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [50, 22, 47, 32, 38, 49], ⟨68, false, (45299/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 8, 93, 34, 98, 14, 92], ⟨236, true, (2797/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [51, 50, 94, 49, 72, 11, 31], ⟨356, false, (5649/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [52, 51, 95, 50, 53, 48], ⟨367, false, (364643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [53, 52, 96, 51, 73, 85, 40], ⟨369, false, (245043/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [54, 53, 97, 52, 71, 49], ⟨568, false, (37691/62500)⟩⟩]
def state43 : List Endpoint := [⟨568, false, (37691/62500)⟩, ⟨369, false, (245043/500000)⟩, ⟨367, false, (364643/1000000)⟩, ⟨356, false, (5649/10000)⟩, ⟨236, true, (2797/20000)⟩, ⟨68, false, (45299/250000)⟩, ⟨468, true, (156113/500000)⟩, ⟨567, true, (53139/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [69, 88, 94, 4, 41, 52, 84], ⟨467, true, (27119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [69, 87, 96, 42, 49, 46, 83], ⟨179, true, (34819/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 10, 95, 96, 99, 45, 44], ⟨368, true, (28101/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 10, 31, 93, 79, 26], ⟨37, false, (589039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 11, 32, 94, 29, 43], ⟨57, true, (166989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 12, 33, 95, 29, 36, 105], ⟨17, true, (74333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 13, 34, 96, 50, 78, 11], ⟨78, false, (142137/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 33, 91, 93, 56, 28, 27], ⟨78, true, (459381/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (459381/1000000)⟩, ⟨78, false, (142137/250000)⟩, ⟨17, true, (74333/500000)⟩, ⟨57, true, (166989/1000000)⟩, ⟨37, false, (589039/1000000)⟩, ⟨368, true, (28101/250000)⟩, ⟨179, true, (34819/200000)⟩, ⟨467, true, (27119/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 34, 92, 94, 14, 21, 41], ⟨678, true, (261301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 7, 92, 93, 110, 109, 43], ⟨67, true, (10861/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [71, 8, 93, 94, 106, 28], ⟨247, true, (117173/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [72, 9, 94, 95, 102, 54, 53], ⟨378, true, (3649/31250)⟩⟩, ⟨.polynomial 75, [34, 7, 102], ⟨35, true, (748793/1000000)⟩⟩, ⟨.polynomial 76, [51, 3, 41], ⟨37, true, (489183/1000000)⟩⟩, ⟨.polynomial 45, [41, 9, 100], ⟨45, true, (401539/1000000)⟩⟩, ⟨.polynomial 46, [116, 113, 21], ⟨48, true, (249113/500000)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (249113/500000)⟩, ⟨45, true, (401539/1000000)⟩, ⟨37, true, (489183/1000000)⟩, ⟨35, true, (748793/1000000)⟩, ⟨378, true, (3649/31250)⟩, ⟨247, true, (117173/500000)⟩, ⟨67, true, (10861/100000)⟩, ⟨678, true, (261301/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨48, true, (249113/500000)⟩, ⟨45, true, (401539/1000000)⟩, ⟨37, true, (489183/1000000)⟩, ⟨35, true, (748793/1000000)⟩, ⟨378, true, (3649/31250)⟩, ⟨247, true, (117173/500000)⟩, ⟨67, true, (10861/100000)⟩, ⟨678, true, (261301/1000000)⟩, ⟨78, true, (459381/1000000)⟩, ⟨78, false, (142137/250000)⟩, ⟨17, true, (74333/500000)⟩, ⟨57, true, (166989/1000000)⟩, ⟨37, false, (589039/1000000)⟩, ⟨368, true, (28101/250000)⟩, ⟨179, true, (34819/200000)⟩, ⟨467, true, (27119/200000)⟩, ⟨568, false, (37691/62500)⟩, ⟨369, false, (245043/500000)⟩, ⟨367, false, (364643/1000000)⟩, ⟨356, false, (5649/10000)⟩, ⟨236, true, (2797/20000)⟩, ⟨567, true, (53139/500000)⟩, ⟨169, true, (87699/500000)⟩, ⟨135, false, (852289/1000000)⟩, ⟨134, false, (329601/500000)⟩, ⟨146, true, (112689/500000)⟩, ⟨135, true, (284289/500000)⟩, ⟨235, true, (264691/500000)⟩, ⟨13, true, (18091/62500)⟩, ⟨367, true, (277117/1000000)⟩, ⟨279, true, (59159/250000)⟩, ⟨237, true, (171691/500000)⟩, ⟨15, true, (131133/1000000)⟩, ⟨358, true, (119789/1000000)⟩, ⟨578, true, (103253/1000000)⟩, ⟨36, true, (3233/31250)⟩, ⟨139, true, (202863/500000)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 33, 35, 40, 44, 45, 46, 47, 51, 52, 54, 56, 63, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 88, [11, 8, 34], ⟨58, true, (729623/1000000)⟩⟩, ⟨.polynomial 77, [7, 78, 8], ⟨78, true, (462911/1000000)⟩⟩, ⟨.polynomial 47, [22, 75, 69], ⟨123, true, (6517/20000)⟩⟩, ⟨.polynomial 48, [8, 33, 65], ⟨249, true, (281991/500000)⟩⟩, ⟨.polynomial 49, [77, 76, 26], ⟨129, true, (180699/500000)⟩⟩, ⟨.polynomial 50, [74, 34, 26], ⟨356, true, (95279/200000)⟩⟩, ⟨.polynomial 66, [71, 21, 27], ⟨456, true, (334873/1000000)⟩⟩, ⟨.polynomial 2, [70, 69, 21], ⟨149, true, (72019/200000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (72019/200000)⟩, ⟨456, true, (334873/1000000)⟩, ⟨356, true, (95279/200000)⟩, ⟨129, true, (180699/500000)⟩, ⟨249, true, (281991/500000)⟩, ⟨123, true, (6517/20000)⟩, ⟨78, true, (462911/1000000)⟩, ⟨58, true, (729623/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 6, [90, 41, 11, 84, 57], ⟨38, true, (23701/200000)⟩⟩, ⟨.polynomial 7, [6, 79, 85, 80, 59], ⟨138, true, (153519/1000000)⟩⟩, ⟨.polynomial 52, [80, 46, 47, 0, 34], ⟨389, true, (146283/1000000)⟩⟩, ⟨.polynomial 8, [86, 73, 7, 74, 51], ⟨247, true, (234367/1000000)⟩⟩, ⟨.polynomial 11, [15, 73, 44, 80, 35], ⟨59, true, (124633/1000000)⟩⟩, ⟨.polynomial 17, [10, 5, 8, 84, 59], ⟨139, true, (101527/250000)⟩⟩, ⟨.polynomial 78, [49, 35, 20, 8, 32], ⟨56, true, (10753/62500)⟩⟩, ⟨.polynomial 68, [0, 28, 92, 9, 31], ⟨36, true, (21107/200000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (21107/200000)⟩, ⟨56, true, (10753/62500)⟩, ⟨139, true, (101527/250000)⟩, ⟨59, true, (124633/1000000)⟩, ⟨247, true, (234367/1000000)⟩, ⟨389, true, (146283/1000000)⟩, ⟨138, true, (153519/1000000)⟩, ⟨38, true, (23701/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 79, [18, 37, 22, 85, 34], ⟨57, true, (42569/250000)⟩⟩, ⟨.polynomial 84, [0, 21, 15, 86, 29], ⟨578, true, (2671/25000)⟩⟩, ⟨.polynomial 18, [9, 82, 17, 88, 70], ⟨358, true, (24281/200000)⟩⟩, ⟨.polynomial 55, [14, 79, 49, 80, 58], ⟨259, true, (215317/1000000)⟩⟩, ⟨.polynomial 58, [12, 4, 6, 100, 57, 99, 44], ⟨69, true, (42221/250000)⟩⟩, ⟨.polynomial 80, [88, 19, 34, 31, 11, 27, 33], ⟨168, true, (64881/500000)⟩⟩, ⟨.polynomial 59, [93, 94, 14, 42, 59, 95, 64], ⟨246, true, (24927/125000)⟩⟩, ⟨.polynomial 89, [24, 36, 87, 7, 23, 17, 74], ⟨346, true, (84359/250000)⟩⟩]
def state48 : List Endpoint := [⟨346, true, (84359/250000)⟩, ⟨246, true, (24927/125000)⟩, ⟨168, true, (64881/500000)⟩, ⟨69, true, (42221/250000)⟩, ⟨259, true, (215317/1000000)⟩, ⟨358, true, (24281/200000)⟩, ⟨578, true, (2671/25000)⟩, ⟨57, true, (42569/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [85, 8, 102, 18, 11, 91, 41], ⟨15, true, (134079/1000000)⟩⟩, ⟨.polynomial 85, [100, 91, 17, 56, 20, 63, 70], ⟨137, true, (160571/500000)⟩⟩, ⟨.polynomial 24, [53, 89, 95, 101, 100, 97, 67], ⟨237, true, (343441/1000000)⟩⟩, ⟨.polynomial 25, [101, 19, 87, 102, 7, 90, 68], ⟨279, true, (236759/1000000)⟩⟩, ⟨.polynomial 26, [22, 91, 49, 99, 97, 53, 69], ⟨367, true, (34977/125000)⟩⟩, ⟨.polynomial 26, [23, 92, 50, 100, 98, 54, 47], ⟨145, true, (68189/200000)⟩⟩, ⟨.polynomial 90, [56, 110, 5, 6, 58, 23, 85], ⟨146, true, (56909/250000)⟩⟩, ⟨.polynomial 27, [34, 94, 6, 69, 59, 96, 54], ⟨47, true, (7209/50000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (7209/50000)⟩, ⟨146, true, (56909/250000)⟩, ⟨145, true, (68189/200000)⟩, ⟨367, true, (34977/125000)⟩, ⟨279, true, (236759/1000000)⟩, ⟨237, true, (343441/1000000)⟩, ⟨137, true, (160571/500000)⟩, ⟨15, true, (134079/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨47, true, (7209/50000)⟩, ⟨146, true, (56909/250000)⟩, ⟨145, true, (68189/200000)⟩, ⟨367, true, (34977/125000)⟩, ⟨279, true, (236759/1000000)⟩, ⟨237, true, (343441/1000000)⟩, ⟨137, true, (160571/500000)⟩, ⟨15, true, (134079/1000000)⟩, ⟨246, true, (24927/125000)⟩, ⟨168, true, (64881/500000)⟩, ⟨69, true, (42221/250000)⟩, ⟨358, true, (24281/200000)⟩, ⟨578, true, (2671/25000)⟩, ⟨57, true, (42569/250000)⟩, ⟨36, true, (21107/200000)⟩, ⟨56, true, (10753/62500)⟩, ⟨139, true, (101527/250000)⟩, ⟨247, true, (234367/1000000)⟩, ⟨389, true, (146283/1000000)⟩, ⟨138, true, (153519/1000000)⟩, ⟨38, true, (23701/200000)⟩, ⟨149, true, (72019/200000)⟩, ⟨456, true, (334873/1000000)⟩, ⟨356, true, (95279/200000)⟩, ⟨129, true, (180699/500000)⟩, ⟨78, true, (462911/1000000)⟩, ⟨48, true, (249113/500000)⟩, ⟨378, true, (3649/31250)⟩, ⟨67, true, (10861/100000)⟩, ⟨678, true, (261301/1000000)⟩, ⟨78, false, (142137/250000)⟩, ⟨37, false, (589039/1000000)⟩, ⟨356, false, (5649/10000)⟩, ⟨567, true, (53139/500000)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 36, 38, 39, 41, 44, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 28, [72, 57, 21, 71, 24, 62, 42], ⟨157, true, (77439/500000)⟩⟩, ⟨.polynomial 82, [15, 16, 24], ⟨35, true, (376989/500000)⟩⟩, ⟨.polynomial 83, [16, 78, 66], ⟨13, true, (58307/200000)⟩⟩, ⟨.polynomial 63, [34, 31, 6], ⟨36, false, (200613/1000000)⟩⟩, ⟨.polynomial 63, [18, 32, 7], ⟨37, true, (493961/1000000)⟩⟩, ⟨.polynomial 86, [18, 30, 17], ⟨58, true, (740027/1000000)⟩⟩, ⟨.polynomial 86, [19, 54, 31], ⟨578, false, (46611/200000)⟩⟩, ⟨.polynomial 64, [83, 81, 16], ⟨18, true, (157881/500000)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (157881/500000)⟩, ⟨578, false, (46611/200000)⟩, ⟨58, true, (740027/1000000)⟩, ⟨37, true, (493961/1000000)⟩, ⟨36, false, (200613/1000000)⟩, ⟨13, true, (58307/200000)⟩, ⟨35, true, (376989/500000)⟩, ⟨157, true, (77439/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 32, [13, 79, 74], ⟨235, true, (529441/1000000)⟩⟩, ⟨.polynomial 33, [26, 13, 68], ⟨249, true, (282063/500000)⟩⟩, ⟨.polynomial 87, [76, 16, 9], ⟨135, true, (28451/50000)⟩⟩, ⟨.polynomial 65, [77, 14, 44], ⟨356, true, (239547/500000)⟩⟩, ⟨.polynomial 65, [44, 15, 45], ⟨357, false, (89403/500000)⟩⟩, ⟨.polynomial 71, [46, 25, 42], ⟨568, true, (474419/1000000)⟩⟩, ⟨.polynomial 73, [36, 46], ⟨345, true, (37489/250000)⟩⟩, ⟨.polynomial 40, [17], ⟨134, false, (131811/200000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (131811/200000)⟩, ⟨345, true, (37489/250000)⟩, ⟨568, true, (474419/1000000)⟩, ⟨357, false, (89403/500000)⟩, ⟨356, true, (239547/500000)⟩, ⟨135, true, (28451/50000)⟩, ⟨249, true, (282063/500000)⟩, ⟨235, true, (529441/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [1], ⟨135, false, (212511/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [73, 25, 94, 95, 92, 41, 38], ⟨169, true, (175499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 87, 28, 96, 31, 89, 75], ⟨567, true, (107417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 7, 34, 33, 45, 86, 80], ⟨468, true, (159787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [51, 23, 48, 34, 40, 50], ⟨68, false, (21473/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 7, 95, 36, 100, 12, 94], ⟨236, true, (8741/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [52, 51, 96, 50, 74, 9, 33], ⟨356, false, (279533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [53, 52, 97, 51, 54, 50], ⟨367, false, (357857/1000000)⟩⟩]
def state52 : List Endpoint := [⟨367, false, (357857/1000000)⟩, ⟨356, false, (279533/500000)⟩, ⟨236, true, (8741/62500)⟩, ⟨68, false, (21473/125000)⟩, ⟨468, true, (159787/500000)⟩, ⟨567, true, (107417/1000000)⟩, ⟨169, true, (175499/1000000)⟩, ⟨135, false, (212511/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [54, 53, 98, 52, 75, 87, 42], ⟨369, false, (121393/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [55, 54, 99, 53, 73, 18], ⟨568, false, (597191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [71, 90, 96, 4, 43, 61, 86], ⟨467, true, (2119/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [71, 89, 98, 44, 51, 48, 85], ⟨179, true, (87097/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [69, 10, 97, 98, 101, 47, 46], ⟨368, true, (112447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 10, 32, 95, 81, 25], ⟨37, false, (583057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 11, 33, 96, 28, 45], ⟨57, true, (86743/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 12, 34, 97, 28, 38, 107], ⟨17, true, (75853/500000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (75853/500000)⟩, ⟨57, true, (86743/500000)⟩, ⟨37, false, (583057/1000000)⟩, ⟨368, true, (112447/1000000)⟩, ⟨179, true, (87097/500000)⟩, ⟨467, true, (2119/15625)⟩, ⟨568, false, (597191/1000000)⟩, ⟨369, false, (121393/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 13, 35, 98, 52, 80, 11], ⟨78, false, (280757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 32, 93, 95, 110, 48, 109], ⟨67, true, (54773/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [72, 33, 94, 96, 60, 28, 26], ⟨78, true, (117043/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [73, 34, 95, 97, 15, 21, 44], ⟨678, true, (26807/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 8, 95, 96, 108, 26], ⟨247, true, (234397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 9, 96, 97, 104, 56, 55], ⟨378, true, (5841/50000)⟩⟩, ⟨.polynomial 75, [33, 7, 104], ⟨35, true, (760447/1000000)⟩⟩, ⟨.polynomial 76, [53, 5, 42], ⟨37, true, (494897/1000000)⟩⟩]
def state54 : List Endpoint := [⟨37, true, (494897/1000000)⟩, ⟨35, true, (760447/1000000)⟩, ⟨378, true, (5841/50000)⟩, ⟨247, true, (234397/1000000)⟩, ⟨678, true, (26807/100000)⟩, ⟨78, true, (117043/250000)⟩, ⟨67, true, (54773/500000)⟩, ⟨78, false, (280757/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨37, true, (494897/1000000)⟩, ⟨35, true, (760447/1000000)⟩, ⟨378, true, (5841/50000)⟩, ⟨247, true, (234397/1000000)⟩, ⟨678, true, (26807/100000)⟩, ⟨78, true, (117043/250000)⟩, ⟨67, true, (54773/500000)⟩, ⟨78, false, (280757/500000)⟩, ⟨17, true, (75853/500000)⟩, ⟨57, true, (86743/500000)⟩, ⟨37, false, (583057/1000000)⟩, ⟨368, true, (112447/1000000)⟩, ⟨179, true, (87097/500000)⟩, ⟨467, true, (2119/15625)⟩, ⟨568, false, (597191/1000000)⟩, ⟨369, false, (121393/250000)⟩, ⟨367, false, (357857/1000000)⟩, ⟨356, false, (279533/500000)⟩, ⟨236, true, (8741/62500)⟩, ⟨468, true, (159787/500000)⟩, ⟨567, true, (107417/1000000)⟩, ⟨169, true, (175499/1000000)⟩, ⟨135, false, (212511/250000)⟩, ⟨134, false, (131811/200000)⟩, ⟨135, true, (28451/50000)⟩, ⟨235, true, (529441/1000000)⟩, ⟨13, true, (58307/200000)⟩, ⟨47, true, (7209/50000)⟩, ⟨146, true, (56909/250000)⟩, ⟨367, true, (34977/125000)⟩, ⟨279, true, (236759/1000000)⟩, ⟨15, true, (134079/1000000)⟩, ⟨358, true, (24281/200000)⟩, ⟨578, true, (2671/25000)⟩, ⟨36, true, (21107/200000)⟩, ⟨139, true, (101527/250000)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨234, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 29, 31, 37, 40, 41, 43, 44, 47, 51, 52, 54, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 45, [27, 9, 64], ⟨45, true, (205333/500000)⟩⟩, ⟨.polynomial 46, [80, 77, 20], ⟨48, true, (252787/500000)⟩⟩, ⟨.polynomial 88, [11, 7, 35], ⟨58, true, (374249/500000)⟩⟩, ⟨.polynomial 77, [9, 79, 7], ⟨78, true, (58827/125000)⟩⟩, ⟨.polynomial 47, [22, 76, 70], ⟨123, true, (10183/31250)⟩⟩, ⟨.polynomial 48, [8, 35, 66], ⟨249, true, (141039/250000)⟩⟩, ⟨.polynomial 49, [78, 77, 27], ⟨129, true, (361499/1000000)⟩⟩, ⟨.polynomial 50, [75, 36, 27], ⟨356, true, (480233/1000000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (480233/1000000)⟩, ⟨129, true, (361499/1000000)⟩, ⟨249, true, (141039/250000)⟩, ⟨123, true, (10183/31250)⟩, ⟨78, true, (58827/125000)⟩, ⟨58, true, (374249/500000)⟩, ⟨48, true, (252787/500000)⟩, ⟨45, true, (205333/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 66, [72, 21, 28], ⟨456, true, (336033/1000000)⟩⟩, ⟨.polynomial 2, [71, 70, 21], ⟨149, true, (180097/500000)⟩⟩, ⟨.polynomial 6, [91, 42, 11, 85, 58], ⟨38, true, (24063/200000)⟩⟩, ⟨.polynomial 7, [6, 80, 86, 81, 60], ⟨138, true, (1919/12500)⟩⟩, ⟨.polynomial 52, [81, 47, 48, 0, 35], ⟨389, true, (14637/100000)⟩⟩, ⟨.polynomial 8, [87, 74, 7, 75, 52], ⟨247, true, (234403/1000000)⟩⟩, ⟨.polynomial 11, [15, 74, 45, 81, 36], ⟨59, true, (31801/250000)⟩⟩, ⟨.polynomial 17, [10, 5, 8, 85, 60], ⟨139, true, (25389/62500)⟩⟩]
def state56 : List Endpoint := [⟨139, true, (25389/62500)⟩, ⟨59, true, (31801/250000)⟩, ⟨247, true, (234403/1000000)⟩, ⟨389, true, (14637/100000)⟩, ⟨138, true, (1919/12500)⟩, ⟨38, true, (24063/200000)⟩, ⟨149, true, (180097/500000)⟩, ⟨456, true, (336033/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 78, [50, 36, 22, 8, 32], ⟨56, true, (35737/200000)⟩⟩, ⟨.polynomial 68, [0, 28, 93, 9, 31], ⟨36, true, (108431/1000000)⟩⟩, ⟨.polynomial 79, [18, 38, 24, 86, 34], ⟨57, true, (8851/50000)⟩⟩, ⟨.polynomial 84, [0, 21, 15, 87, 29], ⟨578, true, (27633/250000)⟩⟩, ⟨.polynomial 91, [57, 40, 88, 33, 36], ⟨457, true, (94181/1000000)⟩⟩, ⟨.polynomial 18, [10, 84, 18, 90, 72], ⟨358, true, (62183/500000)⟩⟩, ⟨.polynomial 55, [15, 81, 52, 82, 60], ⟨259, true, (107699/500000)⟩⟩, ⟨.polynomial 58, [13, 5, 7, 102, 59, 101, 46], ⟨69, true, (170537/1000000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (170537/1000000)⟩, ⟨259, true, (107699/500000)⟩, ⟨358, true, (62183/500000)⟩, ⟨457, true, (94181/1000000)⟩, ⟨578, true, (27633/250000)⟩, ⟨57, true, (8851/50000)⟩, ⟨36, true, (108431/1000000)⟩, ⟨56, true, (35737/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 80, [90, 20, 35, 32, 12, 30, 34], ⟨168, true, (66583/500000)⟩⟩, ⟨.polynomial 59, [95, 96, 15, 43, 61, 97, 66], ⟨246, true, (199439/1000000)⟩⟩, ⟨.polynomial 89, [25, 37, 89, 8, 24, 18, 76], ⟨346, true, (345233/1000000)⟩⟩, ⟨.polynomial 81, [87, 9, 104, 19, 12, 93, 42], ⟨15, true, (137107/1000000)⟩⟩, ⟨.polynomial 24, [53, 90, 96, 102, 101, 98, 68], ⟨237, true, (171727/500000)⟩⟩, ⟨.polynomial 25, [102, 19, 88, 103, 6, 91, 69], ⟨279, true, (236797/1000000)⟩⟩, ⟨.polynomial 26, [22, 92, 50, 100, 98, 58, 70], ⟨367, true, (70629/250000)⟩⟩, ⟨.polynomial 26, [23, 93, 51, 101, 99, 59, 47], ⟨145, true, (350763/1000000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (350763/1000000)⟩, ⟨367, true, (70629/250000)⟩, ⟨279, true, (236797/1000000)⟩, ⟨237, true, (171727/500000)⟩, ⟨15, true, (137107/1000000)⟩, ⟨346, true, (345233/1000000)⟩, ⟨246, true, (199439/1000000)⟩, ⟨168, true, (66583/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨145, true, (350763/1000000)⟩, ⟨367, true, (70629/250000)⟩, ⟨279, true, (236797/1000000)⟩, ⟨237, true, (171727/500000)⟩, ⟨15, true, (137107/1000000)⟩, ⟨346, true, (345233/1000000)⟩, ⟨246, true, (199439/1000000)⟩, ⟨168, true, (66583/500000)⟩, ⟨69, true, (170537/1000000)⟩, ⟨358, true, (62183/500000)⟩, ⟨457, true, (94181/1000000)⟩, ⟨578, true, (27633/250000)⟩, ⟨57, true, (8851/50000)⟩, ⟨36, true, (108431/1000000)⟩, ⟨56, true, (35737/200000)⟩, ⟨139, true, (25389/62500)⟩, ⟨247, true, (234403/1000000)⟩, ⟨389, true, (14637/100000)⟩, ⟨138, true, (1919/12500)⟩, ⟨38, true, (24063/200000)⟩, ⟨149, true, (180097/500000)⟩, ⟨456, true, (336033/1000000)⟩, ⟨356, true, (480233/1000000)⟩, ⟨129, true, (361499/1000000)⟩, ⟨78, true, (58827/125000)⟩, ⟨48, true, (252787/500000)⟩, ⟨35, true, (760447/1000000)⟩, ⟨678, true, (26807/100000)⟩, ⟨67, true, (54773/500000)⟩, ⟨78, false, (280757/500000)⟩, ⟨37, false, (583057/1000000)⟩, ⟨467, true, (2119/15625)⟩, ⟨356, false, (279533/500000)⟩, ⟨567, true, (107417/1000000)⟩, ⟨135, false, (212511/250000)⟩, ⟨135, true, (28451/50000)⟩, ⟨13, true, (58307/200000)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 33, 36, 38, 39, 42, 45, 49, 52, 54, 56, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 90, [35, 78, 4, 5, 36, 21, 54], ⟨146, true, (57833/250000)⟩⟩, ⟨.polynomial 27, [27, 63, 5, 39, 37, 11, 35], ⟨47, true, (4599/31250)⟩⟩, ⟨.polynomial 28, [75, 61, 22, 74, 25, 12, 47], ⟨157, true, (77729/500000)⟩⟩, ⟨.polynomial 82, [16, 17, 25], ⟨35, true, (767349/1000000)⟩⟩, ⟨.polynomial 83, [17, 81, 69], ⟨13, true, (294431/1000000)⟩⟩, ⟨.polynomial 63, [35, 33, 6], ⟨36, false, (38199/200000)⟩⟩, ⟨.polynomial 63, [19, 34, 7], ⟨37, true, (500493/1000000)⟩⟩, ⟨.polynomial 86, [19, 31, 18], ⟨58, true, (94771/125000)⟩⟩]
def state59 : List Endpoint := [⟨58, true, (94771/125000)⟩, ⟨37, true, (500493/1000000)⟩, ⟨36, false, (38199/200000)⟩, ⟨13, true, (294431/1000000)⟩, ⟨35, true, (767349/1000000)⟩, ⟨157, true, (77729/500000)⟩, ⟨47, true, (4599/31250)⟩, ⟨146, true, (57833/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 86, [20, 58, 32], ⟨578, false, (109303/500000)⟩⟩, ⟨.polynomial 64, [86, 84, 16], ⟨18, true, (159583/500000)⟩⟩, ⟨.polynomial 32, [13, 82, 77], ⟨235, true, (264727/500000)⟩⟩, ⟨.polynomial 33, [27, 13, 72], ⟨249, true, (2821/5000)⟩⟩, ⟨.polynomial 65, [79, 13, 45], ⟨356, true, (482933/1000000)⟩⟩, ⟨.polynomial 65, [45, 14, 46], ⟨357, false, (169133/1000000)⟩⟩, ⟨.polynomial 92, [24, 45, 47], ⟨456, true, (168607/500000)⟩⟩, ⟨.polynomial 71, [48, 26, 42], ⟨568, true, (486019/1000000)⟩⟩]
def state60 : List Endpoint := [⟨568, true, (486019/1000000)⟩, ⟨456, true, (168607/500000)⟩, ⟨357, false, (169133/1000000)⟩, ⟨356, true, (482933/1000000)⟩, ⟨249, true, (2821/5000)⟩, ⟨235, true, (264727/500000)⟩, ⟨18, true, (159583/500000)⟩, ⟨578, false, (109303/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [1, 48], ⟨345, true, (152927/1000000)⟩⟩, ⟨.polynomial 40, [17], ⟨134, false, (649237/1000000)⟩⟩, ⟨.polynomial 74, [1], ⟨135, false, (847073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [77, 25, 97, 98, 95, 42, 39], ⟨169, true, (17553/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 28, 99, 32, 92, 79], ⟨567, true, (4347/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 8, 35, 34, 46, 89, 84], ⟨468, true, (325531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [52, 23, 50, 35, 41, 51], ⟨68, false, (80667/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 7, 98, 37, 103, 12, 97], ⟨236, true, (139857/1000000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (139857/1000000)⟩, ⟨68, false, (80667/500000)⟩, ⟨468, true, (325531/1000000)⟩, ⟨567, true, (4347/40000)⟩, ⟨169, true, (17553/100000)⟩, ⟨135, false, (847073/1000000)⟩, ⟨134, false, (649237/1000000)⟩, ⟨345, true, (152927/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [53, 51, 99, 52, 78, 10, 33], ⟨356, false, (275763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [54, 52, 100, 53, 78, 89, 42], ⟨369, false, (239883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [55, 53, 101, 54, 76, 17], ⟨568, false, (589983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [75, 92, 98, 3, 43, 65, 89], ⟨467, true, (67811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [75, 38, 100, 44, 51, 48, 88], ⟨179, true, (174741/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [73, 9, 99, 100, 103, 47, 46], ⟨368, true, (56231/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [5, 9, 31, 97, 84, 24], ⟨37, false, (287869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 10, 32, 98, 27, 45], ⟨57, true, (45333/250000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (45333/250000)⟩, ⟨37, false, (287869/500000)⟩, ⟨368, true, (56231/500000)⟩, ⟨179, true, (174741/1000000)⟩, ⟨467, true, (67811/500000)⟩, ⟨568, false, (589983/1000000)⟩, ⟨369, false, (239883/500000)⟩, ⟨356, false, (275763/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [7, 11, 33, 99, 27, 36, 109], ⟨17, true, (38821/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [8, 12, 34, 100, 52, 83, 10], ⟨78, false, (552983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [9, 13, 35, 101, 9], ⟨367, false, (349851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [76, 32, 97, 45, 113, 49, 112], ⟨67, true, (22187/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [77, 33, 98, 46, 61, 28, 26], ⟨78, true, (476279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [78, 34, 99, 47, 15, 21, 44], ⟨678, true, (27433/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [78, 9, 99, 100, 111, 26], ⟨247, true, (234413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [79, 10, 100, 101, 107, 57, 56], ⟨378, true, (116839/1000000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (116839/1000000)⟩, ⟨247, true, (234413/1000000)⟩, ⟨678, true, (27433/100000)⟩, ⟨78, true, (476279/1000000)⟩, ⟨67, true, (22187/200000)⟩, ⟨367, false, (349851/1000000)⟩, ⟨78, false, (552983/1000000)⟩, ⟨17, true, (38821/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨378, true, (116839/1000000)⟩, ⟨247, true, (234413/1000000)⟩, ⟨678, true, (27433/100000)⟩, ⟨78, true, (476279/1000000)⟩, ⟨67, true, (22187/200000)⟩, ⟨367, false, (349851/1000000)⟩, ⟨78, false, (552983/1000000)⟩, ⟨17, true, (38821/250000)⟩, ⟨57, true, (45333/250000)⟩, ⟨37, false, (287869/500000)⟩, ⟨368, true, (56231/500000)⟩, ⟨179, true, (174741/1000000)⟩, ⟨467, true, (67811/500000)⟩, ⟨568, false, (589983/1000000)⟩, ⟨369, false, (239883/500000)⟩, ⟨356, false, (275763/500000)⟩, ⟨236, true, (139857/1000000)⟩, ⟨468, true, (325531/1000000)⟩, ⟨567, true, (4347/40000)⟩, ⟨169, true, (17553/100000)⟩, ⟨135, false, (847073/1000000)⟩, ⟨134, false, (649237/1000000)⟩, ⟨235, true, (264727/500000)⟩, ⟨37, true, (500493/1000000)⟩, ⟨13, true, (294431/1000000)⟩, ⟨47, true, (4599/31250)⟩, ⟨146, true, (57833/250000)⟩, ⟨367, true, (70629/250000)⟩, ⟨279, true, (236797/1000000)⟩, ⟨15, true, (137107/1000000)⟩, ⟨358, true, (62183/500000)⟩, ⟨457, true, (94181/1000000)⟩, ⟨578, true, (27633/250000)⟩, ⟨36, true, (108431/1000000)⟩, ⟨139, true, (25389/62500)⟩, ⟨138, true, (1919/12500)⟩, ⟨38, true, (24063/200000)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨179, false, (258303/1000000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 29, 33, 35, 38, 39, 41, 42, 44, 49, 50, 51, 53, 55, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [23, 8, 67], ⟨35, true, (30993/40000)⟩⟩, ⟨.polynomial 76, [34, 5, 28], ⟨37, true, (250941/500000)⟩⟩, ⟨.polynomial 45, [27, 10, 33], ⟨45, true, (422681/1000000)⟩⟩, ⟨.polynomial 46, [81, 78, 20], ⟨48, true, (511531/1000000)⟩⟩, ⟨.polynomial 88, [12, 7, 36], ⟨58, true, (768143/1000000)⟩⟩, ⟨.polynomial 77, [9, 80, 7], ⟨78, true, (95653/200000)⟩⟩, ⟨.polynomial 77, [12, 10, 81], ⟨678, false, (43631/125000)⟩⟩, ⟨.polynomial 47, [23, 78, 72], ⟨123, true, (325857/1000000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (325857/1000000)⟩, ⟨678, false, (43631/125000)⟩, ⟨78, true, (95653/200000)⟩, ⟨58, true, (768143/1000000)⟩, ⟨48, true, (511531/1000000)⟩, ⟨45, true, (422681/1000000)⟩, ⟨37, true, (250941/500000)⟩, ⟨35, true, (30993/40000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 48, [9, 36, 69], ⟨249, true, (56421/100000)⟩⟩, ⟨.polynomial 49, [80, 79, 28], ⟨129, true, (36153/100000)⟩⟩, ⟨.polynomial 50, [77, 37, 28], ⟨356, true, (484191/1000000)⟩⟩, ⟨.polynomial 2, [73, 72, 22], ⟨149, true, (360741/1000000)⟩⟩, ⟨.polynomial 93, [11, 16, 45, 20, 21], ⟨56, true, (91723/500000)⟩⟩, ⟨.polynomial 51, [12, 88, 49, 0, 63], ⟨36, true, (13583/125000)⟩⟩, ⟨.polynomial 6, [94, 44, 13, 88, 63], ⟨38, true, (122681/1000000)⟩⟩, ⟨.polynomial 52, [83, 49, 52, 50, 36], ⟨389, true, (743/5000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (743/5000)⟩, ⟨38, true, (122681/1000000)⟩, ⟨36, true, (13583/125000)⟩, ⟨56, true, (91723/500000)⟩, ⟨149, true, (360741/1000000)⟩, ⟨356, true, (484191/1000000)⟩, ⟨129, true, (36153/100000)⟩, ⟨249, true, (56421/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 8, [89, 77, 7, 78, 56], ⟨247, true, (46883/200000)⟩⟩, ⟨.polynomial 11, [16, 77, 46, 83, 37], ⟨59, true, (65113/500000)⟩⟩, ⟨.polynomial 17, [10, 6, 8, 87, 64], ⟨139, true, (203237/500000)⟩⟩, ⟨.polynomial 78, [5, 37, 23, 8, 24], ⟨56, true, (187287/1000000)⟩⟩, ⟨.polynomial 68, [0, 30, 95, 9, 33], ⟨36, true, (14003/125000)⟩⟩, ⟨.polynomial 79, [19, 39, 25, 88, 26], ⟨57, true, (18539/100000)⟩⟩, ⟨.polynomial 84, [0, 22, 16, 89, 31], ⟨578, true, (114877/1000000)⟩⟩, ⟨.polynomial 94, [27, 0, 17, 41, 16], ⟨57, true, (23177/125000)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (23177/125000)⟩, ⟨578, true, (114877/1000000)⟩, ⟨57, true, (18539/100000)⟩, ⟨36, true, (14003/125000)⟩, ⟨56, true, (187287/1000000)⟩, ⟨139, true, (203237/500000)⟩, ⟨59, true, (65113/500000)⟩, ⟨247, true, (46883/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 91, [62, 42, 91, 36, 29], ⟨457, true, (24261/250000)⟩⟩, ⟨.polynomial 18, [10, 88, 20, 93, 76], ⟨358, true, (127517/1000000)⟩⟩, ⟨.polynomial 55, [16, 85, 54, 86, 65], ⟨259, true, (215423/1000000)⟩⟩, ⟨.polynomial 58, [15, 6, 8, 105, 64, 104, 48], ⟨69, true, (175239/1000000)⟩⟩, ⟨.polynomial 80, [93, 22, 38, 35, 63, 32, 37], ⟨168, true, (8573/62500)⟩⟩, ⟨.polynomial 59, [98, 99, 17, 45, 66, 100, 71], ⟨246, true, (199551/1000000)⟩⟩, ⟨.polynomial 89, [27, 40, 93, 9, 26, 19, 80], ⟨346, true, (14113/40000)⟩⟩, ⟨.polynomial 81, [91, 10, 107, 20, 13, 96, 45], ⟨15, true, (8801/62500)⟩⟩]
def state67 : List Endpoint := [⟨15, true, (8801/62500)⟩, ⟨346, true, (14113/40000)⟩, ⟨246, true, (199551/1000000)⟩, ⟨168, true, (8573/62500)⟩, ⟨69, true, (175239/1000000)⟩, ⟨259, true, (215423/1000000)⟩, ⟨358, true, (127517/1000000)⟩, ⟨457, true, (24261/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨15, true, (8801/62500)⟩, ⟨346, true, (14113/40000)⟩, ⟨246, true, (199551/1000000)⟩, ⟨168, true, (8573/62500)⟩, ⟨69, true, (175239/1000000)⟩, ⟨259, true, (215423/1000000)⟩, ⟨358, true, (127517/1000000)⟩, ⟨457, true, (24261/250000)⟩, ⟨57, true, (23177/125000)⟩, ⟨578, true, (114877/1000000)⟩, ⟨36, true, (14003/125000)⟩, ⟨56, true, (187287/1000000)⟩, ⟨139, true, (203237/500000)⟩, ⟨247, true, (46883/200000)⟩, ⟨389, true, (743/5000)⟩, ⟨38, true, (122681/1000000)⟩, ⟨149, true, (360741/1000000)⟩, ⟨356, true, (484191/1000000)⟩, ⟨129, true, (36153/100000)⟩, ⟨78, true, (95653/200000)⟩, ⟨48, true, (511531/1000000)⟩, ⟨35, true, (30993/40000)⟩, ⟨678, true, (27433/100000)⟩, ⟨67, true, (22187/200000)⟩, ⟨367, false, (349851/1000000)⟩, ⟨78, false, (552983/1000000)⟩, ⟨37, false, (287869/500000)⟩, ⟨467, true, (67811/500000)⟩, ⟨356, false, (275763/500000)⟩, ⟨567, true, (4347/40000)⟩, ⟨135, false, (847073/1000000)⟩, ⟨235, true, (264727/500000)⟩, ⟨13, true, (294431/1000000)⟩, ⟨146, true, (57833/250000)⟩, ⟨138, true, (1919/12500)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨349, false, (650557073937/1000000000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨245, false, (613352738349/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨24, false, (301825542387/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 20, 21, 22, 26, 28, 31, 34, 36, 37, 38, 41, 44, 47, 50, 52, 54, 56, 58, 67, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 24, [31, 58, 63, 69, 68, 65, 38], ⟨237, true, (10733/31250)⟩⟩, ⟨.polynomial 25, [69, 17, 56, 70, 6, 59, 39], ⟨279, true, (236917/1000000)⟩⟩, ⟨.polynomial 26, [19, 60, 31, 67, 65, 35, 40], ⟨367, true, (71423/250000)⟩⟩, ⟨.polynomial 26, [20, 61, 32, 68, 66, 36, 27], ⟨145, true, (362823/1000000)⟩⟩, ⟨.polynomial 27, [25, 62, 4, 40, 36, 11, 34], ⟨47, true, (151439/1000000)⟩⟩, ⟨.polynomial 28, [74, 60, 21, 73, 23, 12, 46], ⟨157, true, (78439/500000)⟩⟩, ⟨.polynomial 95, [16, 80, 7], ⟨34, true, (557849/1000000)⟩⟩, ⟨.polynomial 82, [17, 18, 24], ⟨35, true, (391751/500000)⟩⟩]
def state68 : List Endpoint := [⟨35, true, (391751/500000)⟩, ⟨34, true, (557849/1000000)⟩, ⟨157, true, (78439/500000)⟩, ⟨47, true, (151439/1000000)⟩, ⟨145, true, (362823/1000000)⟩, ⟨367, true, (71423/250000)⟩, ⟨279, true, (236917/1000000)⟩, ⟨237, true, (10733/31250)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 83, [18, 81, 69], ⟨13, true, (37253/125000)⟩⟩, ⟨.polynomial 63, [35, 32, 6], ⟨36, false, (179111/1000000)⟩⟩, ⟨.polynomial 63, [20, 33, 7], ⟨37, true, (508651/1000000)⟩⟩, ⟨.polynomial 86, [19, 30, 20], ⟨58, true, (389279/500000)⟩⟩, ⟨.polynomial 86, [20, 58, 31], ⟨578, false, (202561/1000000)⟩⟩, ⟨.polynomial 64, [86, 84, 16], ⟨18, true, (10099/31250)⟩⟩, ⟨.polynomial 32, [13, 82, 77], ⟨235, true, (33091/62500)⟩⟩, ⟨.polynomial 33, [28, 13, 72], ⟨249, true, (141083/250000)⟩⟩]
def state69 : List Endpoint := [⟨249, true, (141083/250000)⟩, ⟨235, true, (33091/62500)⟩, ⟨18, true, (10099/31250)⟩, ⟨578, false, (202561/1000000)⟩, ⟨58, true, (389279/500000)⟩, ⟨37, true, (508651/1000000)⟩, ⟨36, false, (179111/1000000)⟩, ⟨13, true, (37253/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 65, [79, 13, 45], ⟨356, true, (487367/1000000)⟩⟩, ⟨.polynomial 65, [45, 14, 46], ⟨357, false, (157159/1000000)⟩⟩, ⟨.polynomial 92, [25, 45, 47], ⟨456, true, (341341/1000000)⟩⟩, ⟨.polynomial 71, [48, 28, 41], ⟨568, true, (248941/500000)⟩⟩, ⟨.polynomial 73, [1, 48], ⟨345, true, (31463/200000)⟩⟩, ⟨.polynomial 40, [17], ⟨134, false, (637177/1000000)⟩⟩, ⟨.polynomial 74, [1], ⟨135, false, (168537/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [77, 25, 97, 98, 95, 41, 39], ⟨169, true, (175619/1000000)⟩⟩]
def state70 : List Endpoint := [⟨169, true, (175619/1000000)⟩, ⟨135, false, (168537/200000)⟩, ⟨134, false, (637177/1000000)⟩, ⟨345, true, (31463/200000)⟩, ⟨568, true, (248941/500000)⟩, ⟨456, true, (341341/1000000)⟩, ⟨357, false, (157159/1000000)⟩, ⟨356, true, (487367/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 28, 99, 32, 92, 79], ⟨567, true, (110241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 8, 36, 35, 45, 89, 84], ⟨468, true, (165527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [52, 23, 49, 36, 41, 51], ⟨68, false, (74197/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 7, 98, 38, 103, 12, 97], ⟨236, true, (69929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [53, 50, 99, 51, 36, 16], ⟨56, true, (187371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [54, 51, 100, 52, 79, 11, 35], ⟨356, false, (108341/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [55, 52, 101, 53, 79, 90, 44], ⟨369, false, (58957/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [56, 53, 102, 54, 77, 18], ⟨568, false, (580847/1000000)⟩⟩]
def state71 : List Endpoint := [⟨568, false, (580847/1000000)⟩, ⟨369, false, (58957/125000)⟩, ⟨356, false, (108341/200000)⟩, ⟨56, true, (187371/1000000)⟩, ⟨236, true, (69929/500000)⟩, ⟨68, false, (74197/500000)⟩, ⟨468, true, (165527/500000)⟩, ⟨567, true, (110241/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [76, 93, 99, 4, 45, 68, 90], ⟨467, true, (16953/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [76, 40, 101, 46, 51, 49, 89], ⟨179, true, (88041/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 10, 100, 101, 104, 68, 48], ⟨368, true, (112843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [74, 92, 95, 71, 7, 37, 101], ⟨267, true, (11493/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 11, 33, 99, 86, 26], ⟨37, false, (141531/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 12, 34, 100, 29, 8], ⟨57, true, (2994/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 13, 35, 101, 29, 38, 111], ⟨17, true, (159941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 14, 36, 102, 54, 85, 12], ⟨78, false, (541749/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, false, (541749/1000000)⟩, ⟨17, true, (159941/1000000)⟩, ⟨57, true, (2994/15625)⟩, ⟨37, false, (141531/250000)⟩, ⟨267, true, (11493/100000)⟩, ⟨368, true, (112843/1000000)⟩, ⟨179, true, (88041/500000)⟩, ⟨467, true, (16953/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨78, false, (541749/1000000)⟩, ⟨17, true, (159941/1000000)⟩, ⟨57, true, (2994/15625)⟩, ⟨37, false, (141531/250000)⟩, ⟨267, true, (11493/100000)⟩, ⟨368, true, (112843/1000000)⟩, ⟨179, true, (88041/500000)⟩, ⟨467, true, (16953/125000)⟩, ⟨568, false, (580847/1000000)⟩, ⟨369, false, (58957/125000)⟩, ⟨356, false, (108341/200000)⟩, ⟨56, true, (187371/1000000)⟩, ⟨236, true, (69929/500000)⟩, ⟨468, true, (165527/500000)⟩, ⟨567, true, (110241/1000000)⟩, ⟨169, true, (175619/1000000)⟩, ⟨135, false, (168537/200000)⟩, ⟨134, false, (637177/1000000)⟩, ⟨568, true, (248941/500000)⟩, ⟨249, true, (141083/250000)⟩, ⟨235, true, (33091/62500)⟩, ⟨18, true, (10099/31250)⟩, ⟨58, true, (389279/500000)⟩, ⟨37, true, (508651/1000000)⟩, ⟨34, true, (557849/1000000)⟩, ⟨157, true, (78439/500000)⟩, ⟨47, true, (151439/1000000)⟩, ⟨367, true, (71423/250000)⟩, ⟨279, true, (236917/1000000)⟩, ⟨15, true, (8801/62500)⟩, ⟨346, true, (14113/40000)⟩, ⟨168, true, (8573/62500)⟩, ⟨358, true, (127517/1000000)⟩, ⟨457, true, (24261/250000)⟩, ⟨578, true, (114877/1000000)⟩, ⟨36, true, (14003/125000)⟩, ⟨139, true, (203237/500000)⟩, ⟨389, true, (743/5000)⟩, ⟨38, true, (122681/1000000)⟩, ⟨48, true, (511531/1000000)⟩, ⟨138, true, (1919/12500)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨124, false, (783447/1000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨235, false, (681641/1000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 24, 25, 26, 28, 29, 33, 34, 35, 37, 38, 40, 41, 43, 46, 47, 49, 50, 52, 54, 55, 60, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [10, 14, 27, 65, 10], ⟨367, false, (10577/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 26, 62, 34, 77, 12, 76], ⟨67, true, (112753/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 27, 63, 35, 41, 24, 23], ⟨78, true, (484997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 28, 64, 36, 16, 21, 34], ⟨678, true, (28113/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [47, 10, 64, 65, 75, 23], ⟨247, true, (5861/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [48, 11, 65, 66, 71, 45, 42], ⟨378, true, (23461/200000)⟩⟩, ⟨.polynomial 96, [83, 4, 10], ⟨27, true, (320683/1000000)⟩⟩, ⟨.polynomial 75, [30, 9, 72], ⟨35, true, (793267/1000000)⟩⟩]
def state73 : List Endpoint := [⟨35, true, (793267/1000000)⟩, ⟨27, true, (320683/1000000)⟩, ⟨378, true, (23461/200000)⟩, ⟨247, true, (5861/25000)⟩, ⟨678, true, (28113/100000)⟩, ⟨78, true, (484997/1000000)⟩, ⟨67, true, (112753/1000000)⟩, ⟨367, false, (10577/31250)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [43, 6, 35], ⟨37, true, (510469/1000000)⟩⟩, ⟨.polynomial 45, [35, 11, 42], ⟨45, true, (440099/1000000)⟩⟩, ⟨.polynomial 46, [86, 83, 23], ⟨48, true, (258527/500000)⟩⟩, ⟨.polynomial 88, [13, 8, 45], ⟨58, true, (79149/100000)⟩⟩, ⟨.polynomial 77, [10, 85, 8], ⟨78, true, (486883/1000000)⟩⟩, ⟨.polynomial 77, [13, 11, 86], ⟨678, false, (83999/250000)⟩⟩, ⟨.polynomial 47, [26, 83, 77], ⟨123, true, (162929/500000)⟩⟩, ⟨.polynomial 48, [10, 43, 75], ⟨249, true, (564357/1000000)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (564357/1000000)⟩, ⟨123, true, (162929/500000)⟩, ⟨678, false, (83999/250000)⟩, ⟨78, true, (486883/1000000)⟩, ⟨58, true, (79149/100000)⟩, ⟨48, true, (258527/500000)⟩, ⟨45, true, (440099/1000000)⟩, ⟨37, true, (510469/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 49, [85, 84, 31], ⟨129, true, (361619/1000000)⟩⟩, ⟨.polynomial 50, [82, 44, 31], ⟨356, true, (488933/1000000)⟩⟩, ⟨.polynomial 2, [79, 78, 24], ⟨149, true, (181041/500000)⟩⟩, ⟨.polynomial 97, [33, 53, 15], ⟨568, true, (63281/125000)⟩⟩, ⟨.polynomial 98, [11, 93, 58, 18, 20], ⟨36, true, (113163/1000000)⟩⟩, ⟨.polynomial 99, [11, 42, 10, 50, 71], ⟨14, true, (248239/1000000)⟩⟩, ⟨.polynomial 100, [23, 95, 43, 20, 22], ⟨16, true, (23679/250000)⟩⟩, ⟨.polynomial 6, [101, 55, 15, 95, 72], ⟨38, true, (125627/1000000)⟩⟩]
def state75 : List Endpoint := [⟨38, true, (125627/1000000)⟩, ⟨16, true, (23679/250000)⟩, ⟨14, true, (248239/1000000)⟩, ⟨36, true, (113163/1000000)⟩, ⟨568, true, (63281/125000)⟩, ⟨149, true, (181041/500000)⟩, ⟨356, true, (488933/1000000)⟩, ⟨129, true, (361619/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 52, [90, 60, 65, 64, 41], ⟨389, true, (151449/1000000)⟩⟩, ⟨.polynomial 101, [49, 86, 3, 67, 42], ⟨47, true, (157917/1000000)⟩⟩, ⟨.polynomial 8, [97, 86, 10, 87, 69], ⟨247, true, (46889/200000)⟩⟩, ⟨.polynomial 11, [19, 86, 56, 91, 43], ⟨59, true, (16771/125000)⟩⟩, ⟨.polynomial 17, [13, 9, 11, 95, 75], ⟨139, true, (81419/200000)⟩⟩, ⟨.polynomial 78, [8, 43, 27, 11, 28], ⟨56, true, (199737/1000000)⟩⟩, ⟨.polynomial 68, [0, 35, 103, 12, 38], ⟨36, true, (117087/1000000)⟩⟩, ⟨.polynomial 102, [29, 11, 104, 45, 17], ⟨56, true, (200399/1000000)⟩⟩]
def state76 : List Endpoint := [⟨56, true, (200399/1000000)⟩, ⟨36, true, (117087/1000000)⟩, ⟨56, true, (199737/1000000)⟩, ⟨139, true, (81419/200000)⟩, ⟨59, true, (16771/125000)⟩, ⟨247, true, (46889/200000)⟩, ⟨47, true, (157917/1000000)⟩, ⟨389, true, (151449/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨56, true, (200399/1000000)⟩, ⟨36, true, (117087/1000000)⟩, ⟨139, true, (81419/200000)⟩, ⟨59, true, (16771/125000)⟩, ⟨247, true, (46889/200000)⟩, ⟨47, true, (157917/1000000)⟩, ⟨389, true, (151449/1000000)⟩, ⟨38, true, (125627/1000000)⟩, ⟨16, true, (23679/250000)⟩, ⟨568, true, (63281/125000)⟩, ⟨149, true, (181041/500000)⟩, ⟨356, true, (488933/1000000)⟩, ⟨129, true, (361619/1000000)⟩, ⟨678, false, (83999/250000)⟩, ⟨78, true, (486883/1000000)⟩, ⟨58, true, (79149/100000)⟩, ⟨48, true, (258527/500000)⟩, ⟨37, true, (510469/1000000)⟩, ⟨35, true, (793267/1000000)⟩, ⟨27, true, (320683/1000000)⟩, ⟨378, true, (23461/200000)⟩, ⟨678, true, (28113/100000)⟩, ⟨67, true, (112753/1000000)⟩, ⟨367, false, (10577/31250)⟩, ⟨17, true, (159941/1000000)⟩, ⟨37, false, (141531/250000)⟩, ⟨368, true, (112843/1000000)⟩, ⟨467, true, (16953/125000)⟩, ⟨369, false, (58957/125000)⟩, ⟨236, true, (69929/500000)⟩, ⟨567, true, (110241/1000000)⟩, ⟨134, false, (637177/1000000)⟩, ⟨235, true, (33091/62500)⟩, ⟨15, true, (8801/62500)⟩, ⟨346, true, (14113/40000)⟩, ⟨138, true, (1919/12500)⟩, ⟨349, true, (95587/250000)⟩, ⟨347, true, (49087/250000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨249, false, (766917381511/1000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨48, false, (649689/1000000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨39, false, (901155707921/1100000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (555697/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 26, 28, 30, 31, 33, 35, 37, 39, 41, 44, 46, 49, 52, 61, 62, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 79, [17, 30, 22, 58, 23], ⟨57, true, (39449/200000)⟩⟩, ⟨.polynomial 84, [0, 21, 15, 59, 26], ⟨578, true, (120853/1000000)⟩⟩, ⟨.polynomial 94, [24, 0, 16, 32, 15], ⟨57, true, (200303/1000000)⟩⟩, ⟨.polynomial 91, [40, 33, 61, 30, 26], ⟨457, true, (101217/1000000)⟩⟩, ⟨.polynomial 18, [11, 59, 19, 63, 48], ⟨358, true, (131281/1000000)⟩⟩, ⟨.polynomial 103, [35, 21, 3, 73, 14, 10, 18], ⟨45, true, (55129/125000)⟩⟩, ⟨.polynomial 104, [66, 3, 60, 24, 43, 39, 51], ⟨137, true, (4209/12500)⟩⟩, ⟨.polynomial 58, [17, 8, 9, 75, 43, 15, 38], ⟨69, true, (182789/1000000)⟩⟩]
def state77 : List Endpoint := [⟨69, true, (182789/1000000)⟩, ⟨137, true, (4209/12500)⟩, ⟨45, true, (55129/125000)⟩, ⟨358, true, (131281/1000000)⟩, ⟨457, true, (101217/1000000)⟩, ⟨57, true, (200303/1000000)⟩, ⟨578, true, (120853/1000000)⟩, ⟨57, true, (39449/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 105, [68, 30, 64, 13, 42, 32, 33], ⟨146, true, (236297/1000000)⟩⟩, ⟨.polynomial 80, [65, 23, 35, 33, 44, 31, 34], ⟨168, true, (142439/1000000)⟩⟩, ⟨.polynomial 106, [28, 71, 67, 79, 13, 39, 56], ⟨256, true, (144629/1000000)⟩⟩, ⟨.polynomial 89, [5, 37, 66, 12, 27, 22, 54], ⟨346, true, (361863/1000000)⟩⟩, ⟨.polynomial 81, [64, 13, 79, 23, 15, 68, 40], ⟨15, true, (36487/250000)⟩⟩, ⟨.polynomial 24, [45, 67, 71, 77, 76, 73, 52], ⟨237, true, (343457/1000000)⟩⟩, ⟨.polynomial 26, [25, 68, 44, 74, 72, 5, 53], ⟨367, true, (144841/500000)⟩⟩, ⟨.polynomial 26, [26, 69, 45, 75, 73, 6, 38], ⟨145, true, (380267/1000000)⟩⟩]
def state78 : List Endpoint := [⟨145, true, (380267/1000000)⟩, ⟨367, true, (144841/500000)⟩, ⟨237, true, (343457/1000000)⟩, ⟨15, true, (36487/250000)⟩, ⟨346, true, (361863/1000000)⟩, ⟨256, true, (144629/1000000)⟩, ⟨168, true, (142439/1000000)⟩, ⟨146, true, (236297/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 28, [80, 67, 26, 79, 28, 12, 57], ⟨157, true, (7951/50000)⟩⟩, ⟨.polynomial 107, [36, 42, 3], ⟨23, true, (3063/31250)⟩⟩, ⟨.polynomial 95, [19, 86, 6], ⟨34, true, (11439/20000)⟩⟩, ⟨.polynomial 82, [20, 19, 30], ⟨35, true, (806419/1000000)⟩⟩, ⟨.polynomial 108, [67, 17, 78], ⟨37, false, (17611/31250)⟩⟩, ⟨.polynomial 63, [0, 43, 6], ⟨36, false, (161117/1000000)⟩⟩, ⟨.polynomial 63, [23, 44, 7], ⟨37, true, (259761/500000)⟩⟩, ⟨.polynomial 30, [28, 20, 19], ⟨45, true, (459437/1000000)⟩⟩]
def state79 : List Endpoint := [⟨45, true, (459437/1000000)⟩, ⟨37, true, (259761/500000)⟩, ⟨36, false, (161117/1000000)⟩, ⟨37, false, (17611/31250)⟩, ⟨35, true, (806419/1000000)⟩, ⟨34, true, (11439/20000)⟩, ⟨23, true, (3063/31250)⟩, ⟨157, true, (7951/50000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 109, [0, 40, 67], ⟨458, true, (110249/1000000)⟩⟩, ⟨.polynomial 86, [22, 39, 23], ⟨58, true, (808039/1000000)⟩⟩, ⟨.polynomial 86, [23, 69, 40], ⟨578, false, (11191/62500)⟩⟩, ⟨.polynomial 64, [35, 93, 17], ⟨18, true, (66031/200000)⟩⟩, ⟨.polynomial 32, [14, 91, 86], ⟨235, true, (529457/1000000)⟩⟩, ⟨.polynomial 87, [87, 22, 12], ⟨135, true, (29437/50000)⟩⟩, ⟨.polynomial 65, [88, 15, 60], ⟨356, true, (492923/1000000)⟩⟩, ⟨.polynomial 71, [61, 29, 52], ⟨568, true, (16007/31250)⟩⟩]
def state80 : List Endpoint := [⟨568, true, (16007/31250)⟩, ⟨356, true, (492923/1000000)⟩, ⟨135, true, (29437/50000)⟩, ⟨235, true, (529457/1000000)⟩, ⟨18, true, (66031/200000)⟩, ⟨578, false, (11191/62500)⟩, ⟨58, true, (808039/1000000)⟩, ⟨458, true, (110249/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨568, true, (16007/31250)⟩, ⟨356, true, (492923/1000000)⟩, ⟨135, true, (29437/50000)⟩, ⟨235, true, (529457/1000000)⟩, ⟨18, true, (66031/200000)⟩, ⟨578, false, (11191/62500)⟩, ⟨58, true, (808039/1000000)⟩, ⟨458, true, (110249/1000000)⟩, ⟨37, true, (259761/500000)⟩, ⟨36, false, (161117/1000000)⟩, ⟨37, false, (17611/31250)⟩, ⟨35, true, (806419/1000000)⟩, ⟨34, true, (11439/20000)⟩, ⟨23, true, (3063/31250)⟩, ⟨145, true, (380267/1000000)⟩, ⟨367, true, (144841/500000)⟩, ⟨15, true, (36487/250000)⟩, ⟨346, true, (361863/1000000)⟩, ⟨256, true, (144629/1000000)⟩, ⟨168, true, (142439/1000000)⟩, ⟨69, true, (182789/1000000)⟩, ⟨358, true, (131281/1000000)⟩, ⟨457, true, (101217/1000000)⟩, ⟨57, true, (200303/1000000)⟩, ⟨578, true, (120853/1000000)⟩, ⟨56, true, (200399/1000000)⟩, ⟨36, true, (117087/1000000)⟩, ⟨247, true, (46889/200000)⟩, ⟨47, true, (157917/1000000)⟩, ⟨389, true, (151449/1000000)⟩, ⟨38, true, (125627/1000000)⟩, ⟨149, true, (181041/500000)⟩, ⟨129, true, (361619/1000000)⟩, ⟨48, true, (258527/500000)⟩, ⟨678, true, (28113/100000)⟩, ⟨67, true, (112753/1000000)⟩, ⟨17, true, (159941/1000000)⟩, ⟨138, true, (1919/12500)⟩, ⟨347, true, (49087/250000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨45, false, (631771763517/1000000000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨34, false, (73823293401/100000000000)⟩, ⟨29, false, (1096668234001/2200000000000)⟩, ⟨25, false, (63000468163/100000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 27, 28, 29, 30, 32, 33, 36, 37, 38, 39, 42, 44, 48, 53, 54, 56, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 40, [14], ⟨134, false, (619733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [49, 19, 26, 65, 63, 33, 51], ⟨169, true, (35689/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [49, 59, 22, 66, 25, 61, 51], ⟨567, true, (56509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 20, 66, 29, 19, 5, 17], ⟨156, true, (238893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [49, 5, 29, 30, 49], ⟨56, false, (49369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 6, 30, 31, 38, 60, 12], ⟨468, true, (169651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [51, 60, 29, 14, 36, 49], ⟨78, false, (540359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [52, 61, 30, 15, 52], ⟨357, false, (13703/100000)⟩⟩]
def state81 : List Endpoint := [⟨357, false, (13703/100000)⟩, ⟨78, false, (540359/1000000)⟩, ⟨468, true, (169651/500000)⟩, ⟨56, false, (49369/200000)⟩, ⟨156, true, (238893/1000000)⟩, ⟨567, true, (56509/500000)⟩, ⟨169, true, (35689/200000)⟩, ⟨134, false, (619733/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [18, 23, 43, 34, 19, 31], ⟨56, true, (2537/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [19, 24, 44, 35, 39, 2], ⟨68, false, (16169/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [54, 32, 33, 38, 72, 41, 60], ⟨179, true, (22289/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 11, 72, 2, 24, 14, 71], ⟨236, true, (17853/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 46, 73, 47, 35, 18], ⟨56, true, (203081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [6, 47, 74, 48, 49, 17], ⟨16, true, (48209/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [7, 48, 75, 49, 59, 6, 35], ⟨356, false, (26339/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [8, 49, 76, 50, 58, 20], ⟨568, false, (28361/50000)⟩⟩]
def state82 : List Endpoint := [⟨568, false, (28361/50000)⟩, ⟨356, false, (26339/50000)⟩, ⟨16, true, (48209/500000)⟩, ⟨56, true, (203081/1000000)⟩, ⟨236, true, (17853/125000)⟩, ⟨179, true, (22289/125000)⟩, ⟨68, false, (16169/125000)⟩, ⟨56, true, (2537/12500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨568, false, (28361/50000)⟩, ⟨356, false, (26339/50000)⟩, ⟨16, true, (48209/500000)⟩, ⟨56, true, (203081/1000000)⟩, ⟨236, true, (17853/125000)⟩, ⟨179, true, (22289/125000)⟩, ⟨68, false, (16169/125000)⟩, ⟨468, true, (169651/500000)⟩, ⟨56, false, (49369/200000)⟩, ⟨156, true, (238893/1000000)⟩, ⟨567, true, (56509/500000)⟩, ⟨169, true, (35689/200000)⟩, ⟨134, false, (619733/1000000)⟩, ⟨568, true, (16007/31250)⟩, ⟨135, true, (29437/50000)⟩, ⟨18, true, (66031/200000)⟩, ⟨36, false, (161117/1000000)⟩, ⟨34, true, (11439/20000)⟩, ⟨367, true, (144841/500000)⟩, ⟨15, true, (36487/250000)⟩, ⟨168, true, (142439/1000000)⟩, ⟨457, true, (101217/1000000)⟩, ⟨578, true, (120853/1000000)⟩, ⟨36, true, (117087/1000000)⟩, ⟨247, true, (46889/200000)⟩, ⟨47, true, (157917/1000000)⟩, ⟨389, true, (151449/1000000)⟩, ⟨38, true, (125627/1000000)⟩, ⟨138, true, (1919/12500)⟩, ⟨347, true, (49087/250000)⟩, ⟨149, false, (444303/1000000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨129, false, (5986462904291/11000000000000)⟩, ⟨123, false, (534029596527/1000000000000)⟩, ⟨58, false, (433121/500000)⟩, ⟨35, false, (171371/200000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 18, 20, 25, 28, 31, 32, 35, 38, 40, 42, 43, 44, 45, 46, 53, 54, 55, 56, 57, 58, 59, 61, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [33, 38, 43, 4, 24, 29, 37], ⟨467, true, (13563/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [33, 12, 43, 44, 45, 29, 27], ⟨368, true, (11333/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 12, 20, 41, 37, 18], ⟨37, false, (550193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 13, 21, 42, 30, 37, 9], ⟨78, false, (130837/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 14, 22, 43, 18, 13], ⟨157, true, (84243/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 0, 42, 26, 51, 8, 7], ⟨67, true, (5841/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 1, 43, 27, 13, 19, 26], ⟨678, true, (147247/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [37, 12, 43, 44, 47, 35, 33], ⟨378, true, (58951/500000)⟩⟩]
def state83 : List Endpoint := [⟨378, true, (58951/500000)⟩, ⟨678, true, (147247/500000)⟩, ⟨67, true, (5841/50000)⟩, ⟨157, true, (84243/500000)⟩, ⟨78, false, (130837/250000)⟩, ⟨37, false, (550193/1000000)⟩, ⟨368, true, (11333/100000)⟩, ⟨467, true, (13563/100000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [8, 1, 30, 18, 27, 10, 23], ⟨17, true, (33741/200000)⟩⟩, ⟨.polynomial 76, [32, 3, 27], ⟨37, true, (523589/1000000)⟩⟩, ⟨.polynomial 76, [7, 33, 4], ⟨367, false, (158143/500000)⟩⟩, ⟨.polynomial 46, [57, 56, 18], ⟨48, true, (262651/500000)⟩⟩, ⟨.polynomial 110, [14, 57, 32], ⟨18, true, (331857/1000000)⟩⟩, ⟨.polynomial 77, [7, 58, 6], ⟨78, true, (252157/500000)⟩⟩, ⟨.polynomial 77, [10, 8, 59], ⟨678, false, (39191/125000)⟩⟩, ⟨.polynomial 50, [54, 33, 25], ⟨356, true, (4957/10000)⟩⟩]
def state84 : List Endpoint := [⟨356, true, (4957/10000)⟩, ⟨678, false, (39191/125000)⟩, ⟨78, true, (252157/500000)⟩, ⟨18, true, (331857/1000000)⟩, ⟨48, true, (262651/500000)⟩, ⟨367, false, (158143/500000)⟩, ⟨37, true, (523589/1000000)⟩, ⟨17, true, (33741/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 66, [37, 15, 26], ⟨456, true, (69973/200000)⟩⟩, ⟨.polynomial 97, [27, 39, 10], ⟨568, true, (105673/200000)⟩⟩, ⟨.polynomial 98, [8, 63, 45, 12, 14], ⟨36, true, (30271/250000)⟩⟩, ⟨.polynomial 111, [44, 6, 7, 10, 15], ⟨14, true, (26947/100000)⟩⟩, ⟨.polynomial 101, [37, 57, 0, 49, 32], ⟨47, true, (42801/250000)⟩⟩, ⟨.polynomial 78, [2, 31, 15, 5, 29], ⟨367, true, (290029/1000000)⟩⟩, ⟨.polynomial 112, [16, 20, 67, 0, 7], ⟨36, true, (2004/15625)⟩⟩, ⟨.polynomial 102, [17, 5, 68, 33, 8], ⟨56, true, (230391/1000000)⟩⟩]
def state85 : List Endpoint := [⟨56, true, (230391/1000000)⟩, ⟨36, true, (2004/15625)⟩, ⟨367, true, (290029/1000000)⟩, ⟨47, true, (42801/250000)⟩, ⟨14, true, (26947/100000)⟩, ⟨36, true, (30271/250000)⟩, ⟨568, true, (105673/200000)⟩, ⟨456, true, (69973/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨56, true, (230391/1000000)⟩, ⟨36, true, (2004/15625)⟩, ⟨47, true, (42801/250000)⟩, ⟨568, true, (105673/200000)⟩, ⟨456, true, (69973/200000)⟩, ⟨356, true, (4957/10000)⟩, ⟨678, false, (39191/125000)⟩, ⟨78, true, (252157/500000)⟩, ⟨48, true, (262651/500000)⟩, ⟨367, false, (158143/500000)⟩, ⟨37, true, (523589/1000000)⟩, ⟨378, true, (58951/500000)⟩, ⟨67, true, (5841/50000)⟩, ⟨37, false, (550193/1000000)⟩, ⟨368, true, (11333/100000)⟩, ⟨568, false, (28361/50000)⟩, ⟨468, true, (169651/500000)⟩, ⟨567, true, (56509/500000)⟩, ⟨15, true, (36487/250000)⟩, ⟨145, false, (444303/1000000)⟩, ⟨35, false, (171371/200000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (555697/1000000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 21, 22, 24, 31, 34, 43, 55, 59, 61, 62, 63, 65, 70] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 113, [5, 16, 14, 4, 15], ⟨346, true, (183211/500000)⟩⟩, ⟨.polynomial 79, [11, 18, 13, 24, 10], ⟨57, true, (110721/500000)⟩⟩, ⟨.polynomial 84, [0, 13, 9, 25, 15], ⟨578, true, (66349/500000)⟩⟩, ⟨.polynomial 94, [15, 0, 10, 20, 9], ⟨57, true, (115617/500000)⟩⟩, ⟨.polynomial 103, [21, 12, 1, 29, 7, 6, 10], ⟨45, true, (103447/200000)⟩⟩, ⟨.polynomial 114, [29, 5, 27, 0, 4, 23, 25], ⟨146, true, (267967/1000000)⟩⟩, ⟨.polynomial 26, [11, 27, 23, 30, 29, 0, 25], ⟨367, true, (301201/1000000)⟩⟩, ⟨.polynomial 108, [27, 3, 30], ⟨37, false, (532621/1000000)⟩⟩]
def state86 : List Endpoint := [⟨37, false, (532621/1000000)⟩, ⟨367, true, (301201/1000000)⟩, ⟨146, true, (267967/1000000)⟩, ⟨45, true, (103447/200000)⟩, ⟨57, true, (115617/500000)⟩, ⟨578, true, (66349/500000)⟩, ⟨57, true, (110721/500000)⟩, ⟨346, true, (183211/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 63, [0, 20, 1], ⟨36, false, (573/5000)⟩⟩]
def state87 : List Endpoint := [⟨36, false, (573/5000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact false_of_endpoints (index := areaIndex (0,3,6))
    (l := 10) (u := 0) (low := (2004/15625)) (high := (573/5000))
    hstate87 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmppm
