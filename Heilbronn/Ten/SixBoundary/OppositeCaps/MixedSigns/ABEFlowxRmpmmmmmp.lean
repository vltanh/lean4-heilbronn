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

/-! The scalar contradiction of the AB/EF route Rmpmmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (32670484567/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (70885572847/250000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,8) false (65860528901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((65860528901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (140352455953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((140352455953/250000000000))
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
    cap_seed hs (2,5,8) false (16774150043/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((16774150043/20000000000))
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
    cap_seed hs (0,8,9) true (35049/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((35049/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749439/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749439/1000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (328036195251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((328036195251/500000000000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109568624613/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109568624613/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (32670484567/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-32670484567/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (13683493719/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13683493719/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (70885572847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-70885572847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (236198891991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-236198891991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 1 3 5 7 8
def clause : Clause := [[(-1,[357, 18]), (-1,[578, 13]), (-1,[378, 15]), (1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [[(-1,[128, 479]), (1,[189, 247]), (-1,[289, 147]), (-1,[129, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [[(-1,[38, 579]), (1,[389, 57]), (-1,[89, 357]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 5 7 3 6 8 9
def clause : Clause := [[(-1,[368, 579]), (-1,[689, 357]), (1,[389, 567]), (-1,[369, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(-1,[25, 579]), (1,[57, 259]), (-1,[59, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(-1,[48, 578]), (1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(-1,[367, 48]), (1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(-1,[457, 68]), (-1,[578, 46]), (1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 4 1 3 6 7 8
def clause : Clause := [[(-1,[367, 148]), (1,[678, 134]), (-1,[378, 146]), (-1,[368, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 69, 42], ⟨34, true, (316681/1000000)⟩⟩, ⟨.polynomial 1, [7, 39, 35], ⟨347, false, (37541/100000)⟩⟩, ⟨.polynomial 2, [7, 40, 26], ⟨378, false, (68177/200000)⟩⟩, ⟨.polynomial 3, [5, 37, 34], ⟨157, false, (376129/1000000)⟩⟩, ⟨.polynomial 4, [5, 35, 31], ⟨179, false, (344423/1000000)⟩⟩, ⟨.polynomial 5, [84, 70, 83, 75, 24], ⟨28, true, (51683/500000)⟩⟩, ⟨.polynomial 6, [71, 67, 70, 68, 19], ⟨15, true, (103271/1000000)⟩⟩, ⟨.polynomial 7, [63, 53, 62, 58, 16], ⟨239, true, (118907/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (118907/1000000)⟩, ⟨15, true, (103271/1000000)⟩, ⟨28, true, (51683/500000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨157, false, (376129/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨347, false, (37541/100000)⟩, ⟨34, true, (316681/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 49, 61, 51, 12], ⟨234, true, (96621/1000000)⟩⟩, ⟨.polynomial 9, [64, 46, 62, 48, 13], ⟨235, true, (42971/250000)⟩⟩, ⟨.polynomial 9, [65, 47, 63, 49, 22], ⟨138, true, (157853/1000000)⟩⟩, ⟨.polynomial 10, [63, 38, 62, 42, 12], ⟨247, true, (33043/250000)⟩⟩, ⟨.polynomial 11, [55, 40, 53, 43, 10], ⟨148, true, (16439/125000)⟩⟩, ⟨.polynomial 12, [56, 40, 53, 44, 14], ⟨347, true, (12569/100000)⟩⟩, ⟨.polynomial 13, [87, 38, 79, 52, 19], ⟨57, true, (5147/25000)⟩⟩, ⟨.polynomial 14, [8, 48, 80, 50, 32], ⟨158, true, (36817/125000)⟩⟩]
def state1 : List Endpoint := [⟨158, true, (36817/125000)⟩, ⟨57, true, (5147/25000)⟩, ⟨347, true, (12569/100000)⟩, ⟨148, true, (16439/125000)⟩, ⟨247, true, (33043/250000)⟩, ⟨138, true, (157853/1000000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 48, 80, 49, 33], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 16, [56, 41, 55, 1, 22], ⟨157, true, (129347/1000000)⟩⟩, ⟨.polynomial 17, [57, 41, 56, 44, 14], ⟨359, true, (821/6250)⟩⟩, ⟨.polynomial 18, [91, 49, 80, 62, 22], ⟨14, true, (17183/100000)⟩⟩, ⟨.polynomial 19, [75, 50, 66, 63, 29], ⟨139, true, (229143/1000000)⟩⟩, ⟨.polynomial 20, [71, 57, 69, 60, 32], ⟨156, true, (51159/500000)⟩⟩, ⟨.polynomial 21, [16, 59, 87, 75, 30], ⟨38, true, (111339/1000000)⟩⟩, ⟨.polynomial 22, [69, 46, 67, 49, 18], ⟨259, true, (50223/500000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (50223/500000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨156, true, (51159/500000)⟩, ⟨139, true, (229143/1000000)⟩, ⟨14, true, (17183/100000)⟩, ⟨359, true, (821/6250)⟩, ⟨157, true, (129347/1000000)⟩, ⟨589, true, (106073/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [72, 90, 69, 4, 70, 93, 46], ⟨169, true, (1537/15625)⟩⟩, ⟨.polynomial 24, [63, 92, 49, 24, 62, 93, 42], ⟨378, true, (117891/1000000)⟩⟩, ⟨.polynomial 25, [69, 11, 57, 99, 12, 19, 43], ⟨137, true, (213133/1000000)⟩⟩, ⟨.polynomial 26, [65, 89, 51, 99, 1, 20, 32], ⟨17, true, (121599/1000000)⟩⟩, ⟨.polynomial 27, [66, 87, 52, 99, 65, 88, 25], ⟨56, true, (6343/50000)⟩⟩, ⟨.polynomial 28, [54, 23, 74, 94, 5, 88, 42], ⟨256, true, (95291/1000000)⟩⟩, ⟨.polynomial 29, [67, 106, 95, 84, 7, 0, 49], ⟨268, true, (57743/500000)⟩⟩, ⟨.polynomial 30, [96, 76, 14, 107, 95, 0, 44], ⟨256, true, (48587/500000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (48587/500000)⟩, ⟨268, true, (57743/500000)⟩, ⟨256, true, (95291/1000000)⟩, ⟨56, true, (6343/50000)⟩, ⟨17, true, (121599/1000000)⟩, ⟨137, true, (213133/1000000)⟩, ⟨378, true, (117891/1000000)⟩, ⟨169, true, (1537/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [75, 77, 62, 86, 72, 80, 35], ⟨246, true, (67113/500000)⟩⟩, ⟨.polynomial 32, [59, 21, 63, 82, 65, 80, 35], ⟨279, true, (114183/1000000)⟩⟩, ⟨.polynomial 33, [71, 108, 99, 26, 11, 10, 53], ⟨289, true, (97979/500000)⟩⟩, ⟨.polynomial 34, [104, 0, 94, 86, 102, 80, 55], ⟨468, true, (63351/500000)⟩⟩, ⟨.polynomial 35, [96, 1, 93, 81, 95, 2, 56], ⟨678, true, (19801/200000)⟩⟩, ⟨.polynomial 36, [68, 18, 64, 76, 67, 75, 43], ⟨179, true, (7029/50000)⟩⟩, ⟨.polynomial 37, [87, 68, 61, 90, 14, 69, 40], ⟨279, true, (28267/200000)⟩⟩, ⟨.polynomial 38, [77, 26, 63, 82, 76, 70, 41], ⟨378, true, (70179/500000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (70179/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨179, true, (7029/50000)⟩, ⟨678, true, (19801/200000)⟩, ⟨468, true, (63351/500000)⟩, ⟨289, true, (97979/500000)⟩, ⟨279, true, (114183/1000000)⟩, ⟨246, true, (67113/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [78, 70, 63, 83, 21, 71, 42], ⟨379, true, (140333/1000000)⟩⟩, ⟨.polynomial 40, [34, 69, 103, 75, 106, 72, 41], ⟨47, true, (60621/500000)⟩⟩, ⟨.polynomial 41, [79, 105, 107, 78, 19, 20, 61], ⟨168, true, (116379/1000000)⟩⟩, ⟨.polynomial 42, [76, 15, 108, 74, 110, 25, 60], ⟨178, true, (162229/1000000)⟩⟩, ⟨.polynomial 43, [35, 19, 87, 89, 99, 73, 53], ⟨369, true, (146723/1000000)⟩⟩, ⟨.polynomial 44, [116, 103, 0], ⟨39, true, (332723/1000000)⟩⟩, ⟨.polynomial 45, [4, 31, 80], ⟨45, true, (210061/500000)⟩⟩, ⟨.polynomial 46, [116, 106, 11], ⟨48, true, (156351/500000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (156351/500000)⟩, ⟨45, true, (210061/500000)⟩, ⟨39, true, (332723/1000000)⟩, ⟨369, true, (146723/1000000)⟩, ⟨178, true, (162229/1000000)⟩, ⟨168, true, (116379/1000000)⟩, ⟨47, true, (60621/500000)⟩, ⟨379, true, (140333/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨48, true, (156351/500000)⟩, ⟨45, true, (210061/500000)⟩, ⟨39, true, (332723/1000000)⟩, ⟨369, true, (146723/1000000)⟩, ⟨178, true, (162229/1000000)⟩, ⟨168, true, (116379/1000000)⟩, ⟨47, true, (60621/500000)⟩, ⟨379, true, (140333/1000000)⟩, ⟨378, true, (70179/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨179, true, (7029/50000)⟩, ⟨678, true, (19801/200000)⟩, ⟨246, true, (67113/500000)⟩, ⟨256, true, (48587/500000)⟩, ⟨56, true, (6343/50000)⟩, ⟨137, true, (213133/1000000)⟩, ⟨169, true, (1537/15625)⟩, ⟨259, true, (50223/500000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨139, true, (229143/1000000)⟩, ⟨359, true, (821/6250)⟩, ⟨157, true, (129347/1000000)⟩, ⟨57, true, (5147/25000)⟩, ⟨347, true, (12569/100000)⟩, ⟨247, true, (33043/250000)⟩, ⟨138, true, (157853/1000000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨15, true, (103271/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 21, 23, 24, 25, 27, 29, 30, 33, 34, 36, 37, 38, 39, 41, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 82, 84, 86, 87, 89, 91, 93, 96, 100, 101, 103, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120, 121, 122, 123, 124, 125, 127] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [22, 46, 55], ⟨78, false, (115469/200000)⟩⟩, ⟨.polynomial 48, [78, 75, 6], ⟨18, true, (302379/1000000)⟩⟩, ⟨.polynomial 49, [77, 76, 13], ⟨78, true, (57001/200000)⟩⟩, ⟨.polynomial 50, [27, 12, 60], ⟨249, true, (366507/1000000)⟩⟩, ⟨.polynomial 51, [73, 72, 20], ⟨129, true, (17773/62500)⟩⟩, ⟨.polynomial 52, [28, 69, 67], ⟨345, true, (31169/100000)⟩⟩, ⟨.polynomial 53, [29, 13, 63], ⟨349, true, (359023/1000000)⟩⟩, ⟨.polynomial 54, [71, 15, 62], ⟨358, true, (163179/500000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (163179/500000)⟩, ⟨349, true, (359023/1000000)⟩, ⟨345, true, (31169/100000)⟩, ⟨129, true, (17773/62500)⟩, ⟨249, true, (366507/1000000)⟩, ⟨78, true, (57001/200000)⟩, ⟨18, true, (302379/1000000)⟩, ⟨78, false, (115469/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [70, 67, 29], ⟨145, true, (315347/1000000)⟩⟩, ⟨.polynomial 56, [68, 66, 19], ⟨149, true, (16329/50000)⟩⟩, ⟨.polynomial 57, [31, 65, 14], ⟨158, true, (6009/15625)⟩⟩, ⟨.polynomial 58, [11, 64], ⟨248, true, (25447/250000)⟩⟩, ⟨.polynomial 59, [97, 11], ⟨28, true, (60771/500000)⟩⟩, ⟨.polynomial 60, [85, 51], ⟨239, true, (3867/31250)⟩⟩, ⟨.polynomial 61, [5], ⟨134, false, (684653/1000000)⟩⟩, ⟨.polynomial 62, [9], ⟨135, false, (68831/100000)⟩⟩]
def state7 : List Endpoint := [⟨135, false, (68831/100000)⟩, ⟨134, false, (684653/1000000)⟩, ⟨239, true, (3867/31250)⟩, ⟨28, true, (60771/500000)⟩, ⟨248, true, (25447/250000)⟩, ⟨158, true, (6009/15625)⟩, ⟨149, true, (16329/50000)⟩, ⟨145, true, (315347/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [69, 28, 96, 102, 92, 11, 6], ⟨169, true, (6011/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [69, 30, 31, 103, 35, 88, 9], ⟨368, true, (25407/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 86, 91, 104, 101, 44, 38], ⟨356, true, (195481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 0, 33, 100, 19, 85, 80], ⟨468, true, (142059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [69, 83, 97, 101, 42, 84, 41], ⟨567, true, (114153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 84, 98, 102, 100, 13, 10], ⟨568, true, (96681/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 85, 99, 103, 19, 30, 26], ⟨678, true, (81981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 85, 45, 29, 99, 13, 79], ⟨179, true, (81347/500000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (81347/500000)⟩, ⟨678, true, (81981/500000)⟩, ⟨568, true, (96681/250000)⟩, ⟨567, true, (114153/1000000)⟩, ⟨468, true, (142059/1000000)⟩, ⟨356, true, (195481/1000000)⟩, ⟨368, true, (25407/200000)⟩, ⟨169, true, (6011/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [71, 4, 98, 104, 25, 103], ⟨56, true, (347/2500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [72, 5, 99, 105, 53, 16, 14], ⟨156, true, (164737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [72, 4, 100, 1, 72], ⟨56, false, (396501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [73, 5, 101, 2, 27, 88], ⟨468, true, (73941/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [74, 83, 25, 50, 116, 54, 99], ⟨237, true, (59329/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 34, 103, 106, 117, 101, 100], ⟨236, true, (116081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [29, 7, 104, 105, 52, 109], ⟨56, true, (72477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 94, 100, 1, 55, 54, 90], ⟨467, true, (51593/500000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (51593/500000)⟩, ⟨56, true, (72477/500000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨237, true, (59329/500000)⟩, ⟨468, true, (73941/500000)⟩, ⟨56, false, (396501/1000000)⟩, ⟨156, true, (164737/1000000)⟩, ⟨56, true, (347/2500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 95, 101, 2, 28, 25, 22], ⟨469, true, (168419/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [75, 96, 102, 3, 50, 53, 89], ⟨569, true, (99493/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 17, 102, 103, 104, 30], ⟨246, true, (17181/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 18, 103, 104, 62, 102, 28], ⟨346, true, (97619/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [74, 19, 104, 105, 7, 51, 43], ⟨367, true, (137633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 99, 101, 60, 7, 2, 50], ⟨267, true, (106977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [75, 100, 102, 61, 24, 34, 55], ⟨279, true, (148379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [76, 101, 103, 62, 42, 6, 5], ⟨679, true, (73317/500000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (73317/500000)⟩, ⟨279, true, (148379/1000000)⟩, ⟨267, true, (106977/1000000)⟩, ⟨367, true, (137633/1000000)⟩, ⟨346, true, (97619/500000)⟩, ⟨246, true, (17181/125000)⟩, ⟨569, true, (99493/1000000)⟩, ⟨469, true, (168419/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨679, true, (73317/500000)⟩, ⟨279, true, (148379/1000000)⟩, ⟨267, true, (106977/1000000)⟩, ⟨367, true, (137633/1000000)⟩, ⟨346, true, (97619/500000)⟩, ⟨569, true, (99493/1000000)⟩, ⟨467, true, (51593/500000)⟩, ⟨56, true, (72477/500000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨468, true, (73941/500000)⟩, ⟨56, false, (396501/1000000)⟩, ⟨156, true, (164737/1000000)⟩, ⟨179, true, (81347/500000)⟩, ⟨567, true, (114153/1000000)⟩, ⟨368, true, (25407/200000)⟩, ⟨169, true, (6011/40000)⟩, ⟨135, false, (68831/100000)⟩, ⟨134, false, (684653/1000000)⟩, ⟨28, true, (60771/500000)⟩, ⟨248, true, (25447/250000)⟩, ⟨158, true, (6009/15625)⟩, ⟨358, true, (163179/500000)⟩, ⟨349, true, (359023/1000000)⟩, ⟨249, true, (366507/1000000)⟩, ⟨18, true, (302379/1000000)⟩, ⟨48, true, (156351/500000)⟩, ⟨39, true, (332723/1000000)⟩, ⟨178, true, (162229/1000000)⟩, ⟨379, true, (140333/1000000)⟩, ⟨378, true, (70179/500000)⟩, ⟨256, true, (48587/500000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨139, true, (229143/1000000)⟩, ⟨57, true, (5147/25000)⟩, ⟨138, true, (157853/1000000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨15, true, (103271/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 16, 19, 22, 23, 24, 25, 27, 28, 29, 32, 33, 36, 38, 40, 42, 44, 47, 48, 53, 58, 59, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [45, 64, 29, 73, 89, 37, 24], ⟨17, true, (169433/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [46, 65, 30, 74, 32, 56], ⟨78, false, (547249/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [47, 66, 31, 75, 38, 52, 21], ⟨247, false, (411397/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [48, 67, 32, 76, 77, 23], ⟨157, true, (3631/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 0, 72, 75, 91, 11, 88], ⟨67, true, (20319/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 1, 73, 76, 30, 91, 29], ⟨78, true, (369837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 2, 74, 77, 42, 41, 87], ⟨237, true, (27849/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [49, 3, 75, 78, 82, 28, 41], ⟨378, true, (2224/15625)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (2224/15625)⟩, ⟨237, true, (27849/200000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨67, true, (20319/200000)⟩, ⟨157, true, (3631/25000)⟩, ⟨247, false, (411397/1000000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨17, true, (169433/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [49, 20, 74, 76, 87, 31], ⟨247, true, (29503/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [50, 21, 75, 77, 85, 31], ⟨347, true, (139721/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [51, 22, 76, 78, 52, 75], ⟨157, false, (69741/200000)⟩⟩, ⟨.polynomial 63, [6, 24], ⟨58, true, (361299/500000)⟩⟩, ⟨.polynomial 64, [104, 7, 14], ⟨27, true, (75393/250000)⟩⟩, ⟨.polynomial 0, [101, 100, 17], ⟨34, true, (190619/500000)⟩⟩, ⟨.polynomial 65, [102, 9, 17], ⟨37, true, (83057/250000)⟩⟩, ⟨.polynomial 66, [102, 97, 24], ⟨48, true, (166941/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (166941/500000)⟩, ⟨37, true, (83057/250000)⟩, ⟨34, true, (190619/500000)⟩, ⟨27, true, (75393/250000)⟩, ⟨58, true, (361299/500000)⟩, ⟨157, false, (69741/200000)⟩, ⟨347, true, (139721/1000000)⟩, ⟨247, true, (29503/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [71, 10, 80], ⟨57, false, (103347/250000)⟩⟩, ⟨.polynomial 68, [25, 95, 89], ⟨123, true, (302081/1000000)⟩⟩, ⟨.polynomial 69, [9, 19, 84], ⟨249, true, (194447/500000)⟩⟩, ⟨.polynomial 70, [49, 97, 30], ⟨125, true, (354911/1000000)⟩⟩, ⟨.polynomial 71, [98, 97, 35], ⟨129, true, (13451/40000)⟩⟩, ⟨.polynomial 1, [11, 94, 92], ⟨345, true, (325721/1000000)⟩⟩, ⟨.polynomial 72, [12, 50, 88], ⟨349, true, (186527/500000)⟩⟩, ⟨.polynomial 2, [96, 15, 87], ⟨358, true, (20521/62500)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (20521/62500)⟩, ⟨349, true, (186527/500000)⟩, ⟨345, true, (325721/1000000)⟩, ⟨129, true, (13451/40000)⟩, ⟨125, true, (354911/1000000)⟩, ⟨249, true, (194447/500000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨57, false, (103347/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [95, 92, 20], ⟨145, true, (8281/25000)⟩⟩, ⟨.polynomial 4, [93, 91, 37], ⟨149, true, (174347/500000)⟩⟩, ⟨.polynomial 73, [32, 92, 26], ⟨469, true, (17141/50000)⟩⟩, ⟨.polynomial 74, [23, 91, 54], ⟨158, true, (400469/1000000)⟩⟩, ⟨.polynomial 6, [16, 111, 113, 52, 81], ⟨15, true, (27197/250000)⟩⟩, ⟨.polynomial 75, [62, 111, 17, 24, 27], ⟨56, true, (33827/200000)⟩⟩, ⟨.polynomial 76, [66, 104, 12, 8, 47], ⟨235, true, (51391/250000)⟩⟩, ⟨.polynomial 8, [13, 106, 111, 107, 75], ⟨234, true, (24933/250000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (24933/250000)⟩, ⟨235, true, (51391/250000)⟩, ⟨56, true, (33827/200000)⟩, ⟨15, true, (27197/250000)⟩, ⟨158, true, (400469/1000000)⟩, ⟨469, true, (17141/50000)⟩, ⟨149, true, (174347/500000)⟩, ⟨145, true, (8281/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [0, 64, 14, 9, 49], ⟨239, true, (24747/125000)⟩⟩, ⟨.polynomial 9, [15, 9, 113, 107, 85], ⟨138, true, (9313/50000)⟩⟩, ⟨.polynomial 10, [113, 100, 15, 102, 75], ⟨247, true, (1893/12500)⟩⟩, ⟨.polynomial 12, [111, 101, 12, 103, 76], ⟨347, true, (142181/1000000)⟩⟩, ⟨.polynomial 13, [126, 100, 24, 109, 81], ⟨57, true, (210927/1000000)⟩⟩, ⟨.polynomial 15, [25, 106, 122, 107, 94], ⟨589, true, (13741/125000)⟩⟩, ⟨.polynomial 78, [9, 0, 26, 103, 78], ⟨59, true, (47943/500000)⟩⟩, ⟨.polynomial 16, [113, 103, 112, 11, 84], ⟨157, true, (74023/500000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (74023/500000)⟩, ⟨59, true, (47943/500000)⟩, ⟨589, true, (13741/125000)⟩, ⟨57, true, (210927/1000000)⟩, ⟨347, true, (142181/1000000)⟩, ⟨247, true, (1893/12500)⟩, ⟨138, true, (9313/50000)⟩, ⟨239, true, (24747/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨157, true, (74023/500000)⟩, ⟨59, true, (47943/500000)⟩, ⟨57, true, (210927/1000000)⟩, ⟨347, true, (142181/1000000)⟩, ⟨247, true, (1893/12500)⟩, ⟨138, true, (9313/50000)⟩, ⟨239, true, (24747/125000)⟩, ⟨234, true, (24933/250000)⟩, ⟨235, true, (51391/250000)⟩, ⟨56, true, (33827/200000)⟩, ⟨15, true, (27197/250000)⟩, ⟨158, true, (400469/1000000)⟩, ⟨469, true, (17141/50000)⟩, ⟨149, true, (174347/500000)⟩, ⟨145, true, (8281/25000)⟩, ⟨358, true, (20521/62500)⟩, ⟨349, true, (186527/500000)⟩, ⟨129, true, (13451/40000)⟩, ⟨125, true, (354911/1000000)⟩, ⟨249, true, (194447/500000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨57, false, (103347/250000)⟩, ⟨48, true, (166941/500000)⟩, ⟨37, true, (83057/250000)⟩, ⟨34, true, (190619/500000)⟩, ⟨27, true, (75393/250000)⟩, ⟨58, true, (361299/500000)⟩, ⟨157, false, (69741/200000)⟩, ⟨237, true, (27849/200000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨67, true, (20319/200000)⟩, ⟨247, false, (411397/1000000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨17, true, (169433/1000000)⟩, ⟨279, true, (148379/1000000)⟩, ⟨569, true, (99493/1000000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨56, false, (396501/1000000)⟩, ⟨156, true, (164737/1000000)⟩, ⟨179, true, (81347/500000)⟩, ⟨368, true, (25407/200000)⟩, ⟨169, true, (6011/40000)⟩, ⟨135, false, (68831/100000)⟩, ⟨134, false, (684653/1000000)⟩, ⟨28, true, (60771/500000)⟩, ⟨18, true, (302379/1000000)⟩, ⟨39, true, (332723/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 37, 38, 39, 41, 45, 48, 50, 51, 52, 54, 55, 56, 57, 58, 64, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 127, 128, 129, 130, 131, 132, 133, 134] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [82, 71, 81, 73, 27], ⟨359, true, (141691/1000000)⟩⟩, ⟨.polynomial 19, [21, 14, 18, 85, 59], ⟨139, true, (289373/1000000)⟩⟩, ⟨.polynomial 21, [46, 17, 28, 90, 59], ⟨38, true, (63853/500000)⟩⟩, ⟨.polynomial 22, [20, 74, 37, 76, 50], ⟨259, true, (8179/62500)⟩⟩, ⟨.polynomial 79, [17, 97, 2, 96, 20, 95, 47], ⟨69, true, (27469/200000)⟩⟩, ⟨.polynomial 80, [19, 94, 16, 97, 83, 96, 42], ⟨148, true, (48359/250000)⟩⟩, ⟨.polynomial 28, [41, 50, 91, 32, 2, 95, 67], ⟨256, true, (1631/15625)⟩⟩, ⟨.polynomial 81, [80, 4, 5, 33, 6, 52, 49], ⟨89, true, (47911/125000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (47911/125000)⟩, ⟨256, true, (1631/15625)⟩, ⟨148, true, (48359/250000)⟩, ⟨69, true, (27469/200000)⟩, ⟨259, true, (8179/62500)⟩, ⟨38, true, (63853/500000)⟩, ⟨139, true, (289373/1000000)⟩, ⟨359, true, (141691/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [23, 106, 34, 28, 5, 26, 75], ⟨128, true, (168001/500000)⟩⟩, ⟨.polynomial 29, [24, 106, 35, 45, 6, 2, 76], ⟨268, true, (5837/40000)⟩⟩, ⟨.polynomial 31, [94, 95, 23, 46, 26, 96, 62], ⟨246, true, (4199/25000)⟩⟩, ⟨.polynomial 33, [26, 107, 37, 17, 8, 7, 78], ⟨289, true, (71787/250000)⟩⟩, ⟨.polynomial 34, [104, 0, 101, 31, 34, 97, 80], ⟨468, true, (84859/500000)⟩⟩, ⟨.polynomial 83, [24, 19, 18, 9, 28, 30, 55], ⟨289, true, (155503/500000)⟩⟩, ⟨.polynomial 38, [95, 8, 86, 98, 29, 90, 65], ⟨378, true, (79383/500000)⟩⟩, ⟨.polynomial 39, [96, 28, 86, 99, 14, 91, 66], ⟨379, true, (153573/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (153573/1000000)⟩, ⟨378, true, (79383/500000)⟩, ⟨289, true, (155503/500000)⟩, ⟨468, true, (84859/500000)⟩, ⟨289, true, (71787/250000)⟩, ⟨246, true, (4199/25000)⟩, ⟨268, true, (5837/40000)⟩, ⟨128, true, (168001/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 84, [7, 90, 2, 92, 33, 91, 47], ⟨189, true, (222279/1000000)⟩⟩, ⟨.polynomial 85, [14, 88, 9, 98, 63, 89, 38], ⟨389, true, (189811/1000000)⟩⟩, ⟨.polynomial 86, [25, 18, 105, 99, 38, 97, 61], ⟨257, true, (127099/1000000)⟩⟩, ⟨.polynomial 41, [34, 110, 45, 99, 16, 57, 86], ⟨168, true, (135677/1000000)⟩⟩, ⟨.polynomial 42, [98, 53, 46, 96, 42, 20, 85], ⟨178, true, (191867/1000000)⟩⟩, ⟨.polynomial 87, [34, 61, 19, 8, 37, 1, 64], ⟨689, true, (210359/1000000)⟩⟩, ⟨.polynomial 43, [29, 63, 106, 107, 42, 34, 80], ⟨369, true, (18247/100000)⟩⟩, ⟨.polynomial 88, [30, 62, 110, 7, 43, 97, 66], ⟨279, true, (171243/1000000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (171243/1000000)⟩, ⟨369, true, (18247/100000)⟩, ⟨689, true, (210359/1000000)⟩, ⟨178, true, (191867/1000000)⟩, ⟨168, true, (135677/1000000)⟩, ⟨257, true, (127099/1000000)⟩, ⟨389, true, (189811/1000000)⟩, ⟨189, true, (222279/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨279, true, (171243/1000000)⟩, ⟨369, true, (18247/100000)⟩, ⟨689, true, (210359/1000000)⟩, ⟨178, true, (191867/1000000)⟩, ⟨168, true, (135677/1000000)⟩, ⟨257, true, (127099/1000000)⟩, ⟨389, true, (189811/1000000)⟩, ⟨189, true, (222279/1000000)⟩, ⟨379, true, (153573/1000000)⟩, ⟨378, true, (79383/500000)⟩, ⟨468, true, (84859/500000)⟩, ⟨246, true, (4199/25000)⟩, ⟨268, true, (5837/40000)⟩, ⟨256, true, (1631/15625)⟩, ⟨69, true, (27469/200000)⟩, ⟨259, true, (8179/62500)⟩, ⟨38, true, (63853/500000)⟩, ⟨139, true, (289373/1000000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨157, true, (74023/500000)⟩, ⟨59, true, (47943/500000)⟩, ⟨57, true, (210927/1000000)⟩, ⟨347, true, (142181/1000000)⟩, ⟨247, true, (1893/12500)⟩, ⟨239, true, (24747/125000)⟩, ⟨234, true, (24933/250000)⟩, ⟨235, true, (51391/250000)⟩, ⟨56, true, (33827/200000)⟩, ⟨15, true, (27197/250000)⟩, ⟨149, true, (174347/500000)⟩, ⟨129, true, (13451/40000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨37, true, (83057/250000)⟩, ⟨34, true, (190619/500000)⟩, ⟨27, true, (75393/250000)⟩, ⟨58, true, (361299/500000)⟩, ⟨237, true, (27849/200000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨67, true, (20319/200000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 37, 41, 44, 47, 48, 49, 50, 52, 53, 54, 56, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 123] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 89, [88, 14, 77], ⟨29, true, (64669/200000)⟩⟩, ⟨.polynomial 44, [86, 15, 2], ⟨39, true, (82563/200000)⟩⟩, ⟨.polynomial 46, [86, 83, 12], ⟨48, true, (177859/500000)⟩⟩, ⟨.polynomial 90, [30, 58, 84], ⟨568, false, (61409/100000)⟩⟩, ⟨.polynomial 48, [87, 85, 8], ⟨18, true, (321677/1000000)⟩⟩, ⟨.polynomial 91, [86, 19, 7], ⟨89, true, (6886/15625)⟩⟩, ⟨.polynomial 50, [29, 6, 72], ⟨249, true, (415683/1000000)⟩⟩, ⟨.polynomial 92, [85, 19, 11], ⟨128, true, (187301/500000)⟩⟩]
def state19 : List Endpoint := [⟨128, true, (187301/500000)⟩, ⟨249, true, (415683/1000000)⟩, ⟨89, true, (6886/15625)⟩, ⟨18, true, (321677/1000000)⟩, ⟨568, false, (61409/100000)⟩, ⟨48, true, (177859/500000)⟩, ⟨39, true, (82563/200000)⟩, ⟨29, true, (64669/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [30, 81, 79], ⟨345, true, (328181/1000000)⟩⟩, ⟨.polynomial 53, [31, 17, 75], ⟨349, true, (194377/500000)⟩⟩, ⟨.polynomial 54, [83, 19, 74], ⟨358, true, (172383/500000)⟩⟩, ⟨.polynomial 55, [82, 79, 30], ⟨145, true, (167023/500000)⟩⟩, ⟨.polynomial 57, [31, 76, 15], ⟨158, true, (432913/1000000)⟩⟩, ⟨.polynomial 59, [47, 52], ⟨28, true, (140247/1000000)⟩⟩, ⟨.polynomial 93, [3, 10], ⟨368, true, (8613/62500)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (332977/500000)⟩⟩]
def state20 : List Endpoint := [⟨134, false, (332977/500000)⟩, ⟨368, true, (8613/62500)⟩, ⟨28, true, (140247/1000000)⟩, ⟨158, true, (432913/1000000)⟩, ⟨145, true, (167023/500000)⟩, ⟨358, true, (172383/500000)⟩, ⟨349, true, (194377/500000)⟩, ⟨345, true, (328181/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [7], ⟨135, false, (671819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [79, 28, 101, 105, 99, 47, 46], ⟨169, true, (40063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 95, 32, 106, 105, 44, 36], ⟨356, true, (106559/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 96, 33, 107, 51, 55, 27], ⟨367, true, (174083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 97, 34, 108, 41, 25, 83], ⟨567, true, (379/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 93, 104, 106, 56, 10, 8], ⟨568, true, (410819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 94, 105, 107, 59, 31, 25], ⟨678, true, (96689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 95, 106, 108, 17, 29, 30], ⟨689, true, (114989/500000)⟩⟩]
def state21 : List Endpoint := [⟨689, true, (114989/500000)⟩, ⟨678, true, (96689/500000)⟩, ⟨568, true, (410819/1000000)⟩, ⟨567, true, (379/3125)⟩, ⟨367, true, (174083/1000000)⟩, ⟨356, true, (106559/500000)⟩, ⟨169, true, (40063/250000)⟩, ⟨135, false, (671819/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [80, 34, 105, 108, 52, 12, 11], ⟨156, true, (177231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [80, 3, 106, 52, 22, 95], ⟨468, true, (176649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [81, 90, 63, 47, 42, 15], ⟨378, true, (159073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 31, 108, 110, 116, 58, 107], ⟨236, true, (23789/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [67, 5, 109, 66, 49, 63], ⟨56, true, (169993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 101, 107, 1, 22, 19, 58], ⟨469, true, (90967/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 102, 108, 2, 45, 48, 95], ⟨569, true, (105269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [82, 102, 36, 54, 62, 15, 14], ⟨137, false, (269737/500000)⟩⟩]
def state22 : List Endpoint := [⟨137, false, (269737/500000)⟩, ⟨569, true, (105269/1000000)⟩, ⟨469, true, (90967/250000)⟩, ⟨56, true, (169993/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨378, true, (159073/1000000)⟩, ⟨468, true, (176649/1000000)⟩, ⟨156, true, (177231/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [83, 103, 37, 55, 62, 61, 97], ⟨179, true, (21611/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [81, 15, 110, 111, 58, 109, 23], ⟨346, true, (202189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [81, 105, 107, 56, 6, 45, 47], ⟨267, true, (117327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [82, 106, 108, 57, 59, 28, 50], ⟨279, true, (94581/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [82, 100, 9, 109, 69, 93, 33], ⟨47, false, (158169/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [83, 101, 10, 110, 123, 65, 32], ⟨17, true, (22051/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [84, 102, 11, 111, 54, 93], ⟨78, false, (13609/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [85, 103, 12, 112, 113, 26], ⟨157, true, (38443/250000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (38443/250000)⟩, ⟨78, false, (13609/25000)⟩, ⟨17, true, (22051/125000)⟩, ⟨47, false, (158169/500000)⟩, ⟨279, true, (94581/500000)⟩, ⟨267, true, (117327/1000000)⟩, ⟨346, true, (202189/1000000)⟩, ⟨179, true, (21611/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨157, true, (38443/250000)⟩, ⟨78, false, (13609/25000)⟩, ⟨17, true, (22051/125000)⟩, ⟨47, false, (158169/500000)⟩, ⟨279, true, (94581/500000)⟩, ⟨267, true, (117327/1000000)⟩, ⟨346, true, (202189/1000000)⟩, ⟨179, true, (21611/125000)⟩, ⟨137, false, (269737/500000)⟩, ⟨569, true, (105269/1000000)⟩, ⟨469, true, (90967/250000)⟩, ⟨56, true, (169993/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨378, true, (159073/1000000)⟩, ⟨468, true, (176649/1000000)⟩, ⟨156, true, (177231/1000000)⟩, ⟨689, true, (114989/500000)⟩, ⟨567, true, (379/3125)⟩, ⟨367, true, (174083/1000000)⟩, ⟨356, true, (106559/500000)⟩, ⟨169, true, (40063/250000)⟩, ⟨135, false, (671819/1000000)⟩, ⟨134, false, (332977/500000)⟩, ⟨368, true, (8613/62500)⟩, ⟨28, true, (140247/1000000)⟩, ⟨349, true, (194377/500000)⟩, ⟨128, true, (187301/500000)⟩, ⟨249, true, (415683/1000000)⟩, ⟨18, true, (321677/1000000)⟩, ⟨48, true, (177859/500000)⟩, ⟨39, true, (82563/200000)⟩, ⟨29, true, (64669/200000)⟩, ⟨178, true, (191867/1000000)⟩, ⟨379, true, (153573/1000000)⟩, ⟨69, true, (27469/200000)⟩, ⟨139, true, (289373/1000000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨59, true, (47943/500000)⟩, ⟨57, true, (210927/1000000)⟩, ⟨239, true, (24747/125000)⟩, ⟨234, true, (24933/250000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨58, true, (361299/500000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 35, 37, 38, 39, 43, 48, 54, 57, 58, 60, 61, 64, 65, 71, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 0, 70, 73, 86, 11, 85], ⟨67, true, (105737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 1, 71, 74, 30, 43, 29], ⟨78, true, (198659/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 9, 70, 72, 42, 43, 41], ⟨237, true, (30487/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [49, 10, 71, 73, 84, 30], ⟨247, true, (156137/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [50, 11, 72, 74, 82, 29], ⟨347, true, (144933/1000000)⟩⟩, ⟨.polynomial 63, [4, 22], ⟨58, true, (733867/1000000)⟩⟩, ⟨.polynomial 64, [95, 5, 11], ⟨27, true, (9877/31250)⟩⟩, ⟨.polynomial 0, [94, 93, 13], ⟨34, true, (388189/1000000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (388189/1000000)⟩, ⟨27, true, (9877/31250)⟩, ⟨58, true, (733867/1000000)⟩, ⟨347, true, (144933/1000000)⟩, ⟨247, true, (156137/1000000)⟩, ⟨237, true, (30487/200000)⟩, ⟨78, true, (198659/500000)⟩, ⟨67, true, (105737/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 94, [95, 19, 27], ⟨35, true, (476111/1000000)⟩⟩, ⟨.polynomial 65, [96, 8, 27], ⟨37, true, (18641/50000)⟩⟩, ⟨.polynomial 66, [96, 93, 24], ⟨48, true, (362649/1000000)⟩⟩, ⟨.polynomial 67, [69, 9, 77], ⟨57, false, (385907/1000000)⟩⟩, ⟨.polynomial 95, [95, 46, 28], ⟨89, true, (460323/1000000)⟩⟩, ⟨.polynomial 68, [25, 93, 87], ⟨123, true, (60989/200000)⟩⟩, ⟨.polynomial 69, [10, 18, 82], ⟨249, true, (438299/1000000)⟩⟩, ⟨.polynomial 71, [95, 94, 35], ⟨129, true, (86563/250000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (86563/250000)⟩, ⟨249, true, (438299/1000000)⟩, ⟨123, true, (60989/200000)⟩, ⟨89, true, (460323/1000000)⟩, ⟨57, false, (385907/1000000)⟩, ⟨48, true, (362649/1000000)⟩, ⟨37, true, (18641/50000)⟩, ⟨35, true, (476111/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [11, 91, 89], ⟨345, true, (330933/1000000)⟩⟩, ⟨.polynomial 72, [12, 50, 85], ⟨349, true, (195753/500000)⟩⟩, ⟨.polynomial 2, [93, 31, 84], ⟨358, true, (345073/1000000)⟩⟩, ⟨.polynomial 3, [92, 89, 19], ⟨145, true, (84943/250000)⟩⟩, ⟨.polynomial 4, [90, 88, 27], ⟨149, true, (44861/125000)⟩⟩, ⟨.polynomial 74, [21, 87, 53], ⟨158, true, (438639/1000000)⟩⟩, ⟨.polynomial 6, [16, 106, 59, 50, 78], ⟨15, true, (113091/1000000)⟩⟩, ⟨.polynomial 75, [61, 106, 17, 22, 24], ⟨56, true, (89291/500000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (89291/500000)⟩, ⟨15, true, (113091/1000000)⟩, ⟨158, true, (438639/1000000)⟩, ⟨149, true, (44861/125000)⟩, ⟨145, true, (84943/250000)⟩, ⟨358, true, (345073/1000000)⟩, ⟨349, true, (195753/500000)⟩, ⟨345, true, (330933/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 76, [64, 100, 10, 7, 46], ⟨235, true, (217171/1000000)⟩⟩, ⟨.polynomial 8, [11, 102, 107, 103, 73], ⟨234, true, (50059/500000)⟩⟩, ⟨.polynomial 77, [0, 61, 12, 8, 48], ⟨239, true, (222777/1000000)⟩⟩, ⟨.polynomial 10, [108, 95, 12, 97, 73], ⟨247, true, (80051/500000)⟩⟩, ⟨.polynomial 12, [106, 96, 10, 98, 74], ⟨347, true, (18177/125000)⟩⟩, ⟨.polynomial 13, [20, 95, 23, 104, 78], ⟨57, true, (53393/250000)⟩⟩, ⟨.polynomial 15, [24, 101, 67, 102, 89], ⟨589, true, (27959/250000)⟩⟩, ⟨.polynomial 78, [8, 0, 25, 98, 76], ⟨59, true, (9799/100000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (9799/100000)⟩, ⟨589, true, (27959/250000)⟩, ⟨57, true, (53393/250000)⟩, ⟨347, true, (18177/125000)⟩, ⟨247, true, (80051/500000)⟩, ⟨239, true, (222777/1000000)⟩, ⟨234, true, (50059/500000)⟩, ⟨235, true, (217171/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [108, 98, 107, 10, 81], ⟨157, true, (154783/1000000)⟩⟩, ⟨.polynomial 19, [19, 12, 17, 111, 86], ⟨139, true, (74771/250000)⟩⟩, ⟨.polynomial 96, [24, 100, 32, 109, 22], ⟨378, true, (46399/250000)⟩⟩, ⟨.polynomial 21, [59, 16, 29, 117, 87], ⟨38, true, (139077/1000000)⟩⟩, ⟨.polynomial 97, [118, 14, 62, 17, 88], ⟨138, true, (101381/500000)⟩⟩, ⟨.polynomial 22, [21, 102, 41, 104, 80], ⟨259, true, (14457/100000)⟩⟩, ⟨.polynomial 79, [17, 125, 4, 124, 20, 123, 60], ⟨69, true, (73279/500000)⟩⟩, ⟨.polynomial 28, [48, 63, 118, 33, 1, 122, 95], ⟨256, true, (110083/1000000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (110083/1000000)⟩, ⟨69, true, (73279/500000)⟩, ⟨259, true, (14457/100000)⟩, ⟨138, true, (101381/500000)⟩, ⟨38, true, (139077/1000000)⟩, ⟨378, true, (46399/250000)⟩, ⟨139, true, (74771/250000)⟩, ⟨157, true, (154783/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 98, [23, 120, 20, 52, 118, 0, 61], ⟨246, true, (44429/250000)⟩⟩, ⟨.polynomial 99, [19, 53, 4, 1, 22, 121, 62], ⟨268, true, (158653/1000000)⟩⟩, ⟨.polynomial 33, [23, 73, 36, 15, 6, 4, 103], ⟨289, true, (337179/1000000)⟩⟩, ⟨.polynomial 34, [129, 0, 126, 28, 32, 122, 105], ⟨468, true, (95631/500000)⟩⟩, ⟨.polynomial 39, [119, 23, 109, 122, 80, 114, 91], ⟨379, true, (155259/1000000)⟩⟩, ⟨.polynomial 40, [22, 114, 73, 118, 39, 115, 90], ⟨47, true, (131647/1000000)⟩⟩, ⟨.polynomial 100, [74, 114, 33, 116, 130, 115, 49], ⟨189, true, (6431/25000)⟩⟩, ⟨.polynomial 85, [11, 112, 34, 122, 77, 113, 35], ⟨389, true, (121967/500000)⟩⟩]
def state29 : List Endpoint := [⟨389, true, (121967/500000)⟩, ⟨189, true, (6431/25000)⟩, ⟨47, true, (131647/1000000)⟩, ⟨379, true, (155259/1000000)⟩, ⟨468, true, (95631/500000)⟩, ⟨289, true, (337179/1000000)⟩, ⟨268, true, (158653/1000000)⟩, ⟨246, true, (44429/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨389, true, (121967/500000)⟩, ⟨189, true, (6431/25000)⟩, ⟨47, true, (131647/1000000)⟩, ⟨379, true, (155259/1000000)⟩, ⟨468, true, (95631/500000)⟩, ⟨268, true, (158653/1000000)⟩, ⟨246, true, (44429/250000)⟩, ⟨69, true, (73279/500000)⟩, ⟨259, true, (14457/100000)⟩, ⟨38, true, (139077/1000000)⟩, ⟨378, true, (46399/250000)⟩, ⟨139, true, (74771/250000)⟩, ⟨157, true, (154783/1000000)⟩, ⟨59, true, (9799/100000)⟩, ⟨57, true, (53393/250000)⟩, ⟨347, true, (18177/125000)⟩, ⟨247, true, (80051/500000)⟩, ⟨239, true, (222777/1000000)⟩, ⟨234, true, (50059/500000)⟩, ⟨235, true, (217171/1000000)⟩, ⟨56, true, (89291/500000)⟩, ⟨15, true, (113091/1000000)⟩, ⟨149, true, (44861/125000)⟩, ⟨358, true, (345073/1000000)⟩, ⟨349, true, (195753/500000)⟩, ⟨129, true, (86563/250000)⟩, ⟨123, true, (60989/200000)⟩, ⟨48, true, (362649/1000000)⟩, ⟨37, true, (18641/50000)⟩, ⟨34, true, (388189/1000000)⟩, ⟨27, true, (9877/31250)⟩, ⟨58, true, (733867/1000000)⟩, ⟨237, true, (30487/200000)⟩, ⟨78, true, (198659/500000)⟩, ⟨67, true, (105737/1000000)⟩, ⟨78, false, (13609/25000)⟩, ⟨17, true, (22051/125000)⟩, ⟨279, true, (94581/500000)⟩, ⟨137, false, (269737/500000)⟩, ⟨469, true, (90967/250000)⟩, ⟨156, true, (177231/1000000)⟩, ⟨356, true, (106559/500000)⟩, ⟨169, true, (40063/250000)⟩, ⟨134, false, (332977/500000)⟩, ⟨368, true, (8613/62500)⟩, ⟨359, true, (141691/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 32, 34, 37, 38, 40, 41, 42, 45, 46, 47, 49, 50, 52, 56, 58, 63, 67, 68, 70, 71, 84, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 86, [18, 12, 83, 77, 26, 75, 43], ⟨257, true, (66083/500000)⟩⟩, ⟨.polynomial 41, [24, 88, 32, 77, 10, 41, 64], ⟨168, true, (142777/1000000)⟩⟩, ⟨.polynomial 42, [76, 38, 33, 74, 29, 14, 63], ⟨178, true, (204039/1000000)⟩⟩, ⟨.polynomial 87, [25, 47, 14, 7, 27, 1, 46], ⟨689, true, (244099/1000000)⟩⟩, ⟨.polynomial 43, [22, 46, 84, 85, 30, 43, 59], ⟨369, true, (192159/1000000)⟩⟩, ⟨.polynomial 101, [94, 25, 46], ⟨35, true, (4847/10000)⟩⟩, ⟨.polynomial 44, [95, 13, 1], ⟨39, true, (431717/1000000)⟩⟩, ⟨.polynomial 45, [9, 21, 82], ⟨45, true, (438219/1000000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (438219/1000000)⟩, ⟨39, true, (431717/1000000)⟩, ⟨35, true, (4847/10000)⟩, ⟨369, true, (192159/1000000)⟩, ⟨689, true, (244099/1000000)⟩, ⟨178, true, (204039/1000000)⟩, ⟨168, true, (142777/1000000)⟩, ⟨257, true, (66083/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [96, 93, 12], ⟨48, true, (188631/500000)⟩⟩, ⟨.polynomial 90, [29, 69, 94], ⟨568, false, (604643/1000000)⟩⟩, ⟨.polynomial 48, [97, 95, 8], ⟨18, true, (328777/1000000)⟩⟩, ⟨.polynomial 91, [96, 18, 7], ⟨89, true, (483657/1000000)⟩⟩, ⟨.polynomial 50, [28, 49, 82], ⟨249, true, (55283/125000)⟩⟩, ⟨.polynomial 92, [95, 18, 11], ⟨128, true, (39443/100000)⟩⟩, ⟨.polynomial 52, [29, 91, 89], ⟨345, true, (41427/125000)⟩⟩, ⟨.polynomial 53, [30, 18, 85], ⟨349, true, (15747/40000)⟩⟩]
def state31 : List Endpoint := [⟨349, true, (15747/40000)⟩, ⟨345, true, (41427/125000)⟩, ⟨128, true, (39443/100000)⟩, ⟨249, true, (55283/125000)⟩, ⟨89, true, (483657/1000000)⟩, ⟨18, true, (328777/1000000)⟩, ⟨568, false, (604643/1000000)⟩, ⟨48, true, (188631/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [93, 26, 84], ⟨358, true, (92899/250000)⟩⟩, ⟨.polynomial 54, [94, 68, 27], ⟨578, false, (248289/1000000)⟩⟩, ⟨.polynomial 102, [56, 65, 15], ⟨138, false, (4227/6250)⟩⟩, ⟨.polynomial 55, [94, 91, 31], ⟨145, true, (340783/1000000)⟩⟩, ⟨.polynomial 57, [32, 88, 17], ⟨158, true, (225911/500000)⟩⟩, ⟨.polynomial 59, [51, 56], ⟨28, true, (147879/1000000)⟩⟩, ⟨.polynomial 93, [5, 12], ⟨368, true, (37991/250000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (659217/1000000)⟩⟩]
def state32 : List Endpoint := [⟨134, false, (659217/1000000)⟩, ⟨368, true, (37991/250000)⟩, ⟨28, true, (147879/1000000)⟩, ⟨158, true, (225911/500000)⟩, ⟨145, true, (340783/1000000)⟩, ⟨138, false, (4227/6250)⟩, ⟨578, false, (248289/1000000)⟩, ⟨358, true, (92899/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 62, [9], ⟨135, false, (83573/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [91, 31, 113, 116, 111, 50, 47], ⟨169, true, (162971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 107, 33, 117, 20, 45, 71], ⟨356, true, (219323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 108, 34, 118, 55, 59, 30], ⟨367, true, (37989/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 109, 35, 119, 42, 27, 95], ⟨567, true, (61817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [91, 105, 116, 118, 21, 14, 9], ⟨456, true, (347883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [92, 106, 117, 119, 61, 13, 9], ⟨568, true, (434321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [93, 107, 118, 120, 64, 41, 28], ⟨678, true, (109111/500000)⟩⟩]
def state33 : List Endpoint := [⟨678, true, (109111/500000)⟩, ⟨568, true, (434321/1000000)⟩, ⟨456, true, (347883/1000000)⟩, ⟨567, true, (61817/500000)⟩, ⟨367, true, (37989/200000)⟩, ⟨356, true, (219323/1000000)⟩, ⟨169, true, (162971/1000000)⟩, ⟨135, false, (83573/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 108, 119, 121, 20, 32, 33], ⟨689, true, (279801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [93, 2, 118, 53, 93], ⟨56, false, (43613/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [94, 3, 119, 54, 25, 108], ⟨468, true, (196869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [94, 33, 120, 122, 127, 61, 119], ⟨236, true, (1193/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [71, 4, 121, 70, 50, 67], ⟨56, true, (89517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [72, 5, 122, 71, 73, 26], ⟨16, true, (93999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [73, 6, 123, 72, 101, 115, 21], ⟨356, false, (1871/4000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [74, 7, 124, 73, 60, 51, 18], ⟨156, true, (186009/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (186009/1000000)⟩, ⟨356, false, (1871/4000)⟩, ⟨16, true, (93999/1000000)⟩, ⟨56, true, (89517/500000)⟩, ⟨236, true, (1193/10000)⟩, ⟨468, true, (196869/1000000)⟩, ⟨56, false, (43613/125000)⟩, ⟨689, true, (279801/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨156, true, (186009/1000000)⟩, ⟨356, false, (1871/4000)⟩, ⟨16, true, (93999/1000000)⟩, ⟨56, true, (89517/500000)⟩, ⟨236, true, (1193/10000)⟩, ⟨468, true, (196869/1000000)⟩, ⟨56, false, (43613/125000)⟩, ⟨689, true, (279801/1000000)⟩, ⟨678, true, (109111/500000)⟩, ⟨456, true, (347883/1000000)⟩, ⟨567, true, (61817/500000)⟩, ⟨367, true, (37989/200000)⟩, ⟨356, true, (219323/1000000)⟩, ⟨169, true, (162971/1000000)⟩, ⟨135, false, (83573/125000)⟩, ⟨134, false, (659217/1000000)⟩, ⟨368, true, (37991/250000)⟩, ⟨28, true, (147879/1000000)⟩, ⟨158, true, (225911/500000)⟩, ⟨138, false, (4227/6250)⟩, ⟨578, false, (248289/1000000)⟩, ⟨358, true, (92899/250000)⟩, ⟨349, true, (15747/40000)⟩, ⟨128, true, (39443/100000)⟩, ⟨249, true, (55283/125000)⟩, ⟨18, true, (328777/1000000)⟩, ⟨48, true, (188631/500000)⟩, ⟨39, true, (431717/1000000)⟩, ⟨35, true, (4847/10000)⟩, ⟨178, true, (204039/1000000)⟩, ⟨168, true, (142777/1000000)⟩, ⟨257, true, (66083/500000)⟩, ⟨379, true, (155259/1000000)⟩, ⟨69, true, (73279/500000)⟩, ⟨259, true, (14457/100000)⟩, ⟨38, true, (139077/1000000)⟩, ⟨378, true, (46399/250000)⟩, ⟨139, true, (74771/250000)⟩, ⟨59, true, (9799/100000)⟩, ⟨347, true, (18177/125000)⟩, ⟨247, true, (80051/500000)⟩, ⟨239, true, (222777/1000000)⟩, ⟨234, true, (50059/500000)⟩, ⟨15, true, (113091/1000000)⟩, ⟨149, true, (44861/125000)⟩, ⟨129, true, (86563/250000)⟩, ⟨123, true, (60989/200000)⟩, ⟨34, true, (388189/1000000)⟩, ⟨58, true, (733867/1000000)⟩, ⟨67, true, (105737/1000000)⟩, ⟨78, false, (13609/25000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 37, 38, 39, 43, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 61, 62, 65, 66, 69, 71, 74, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [50, 8, 91, 49, 66, 20], ⟨568, false, (149687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 83, 89, 5, 25, 23, 45], ⟨469, true, (375637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 84, 90, 6, 36, 53, 77], ⟨569, true, (26803/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [65, 84, 34, 43, 49, 18, 17], ⟨137, false, (66947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 85, 35, 44, 49, 48, 79], ⟨179, true, (178063/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [64, 18, 92, 93, 47, 91, 27], ⟨346, true, (203253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [64, 87, 89, 45, 47, 30, 40], ⟨279, true, (206839/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [64, 81, 43, 90, 54, 74, 33], ⟨47, false, (77827/250000)⟩⟩]
def state35 : List Endpoint := [⟨47, false, (77827/250000)⟩, ⟨279, true, (206839/1000000)⟩, ⟨346, true, (203253/1000000)⟩, ⟨179, true, (178063/1000000)⟩, ⟨137, false, (66947/125000)⟩, ⟨569, true, (26803/250000)⟩, ⟨469, true, (375637/1000000)⟩, ⟨568, false, (149687/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 82, 44, 91, 36, 56], ⟨57, true, (13443/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [66, 83, 45, 92, 104, 52, 34], ⟨17, true, (90223/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [67, 84, 46, 93, 45, 76], ⟨78, false, (542353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [68, 85, 47, 94, 95, 29], ⟨157, true, (15711/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 0, 90, 93, 105, 15, 14], ⟨67, true, (53699/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 1, 91, 94, 39, 61, 38], ⟨78, true, (409347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [69, 9, 90, 92, 56, 60, 55], ⟨237, true, (4923/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [70, 10, 91, 93, 104, 39], ⟨247, true, (80399/500000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (80399/500000)⟩, ⟨237, true, (4923/31250)⟩, ⟨78, true, (409347/1000000)⟩, ⟨67, true, (53699/500000)⟩, ⟨157, true, (15711/100000)⟩, ⟨78, false, (542353/1000000)⟩, ⟨17, true, (90223/500000)⟩, ⟨57, true, (13443/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [71, 11, 92, 94, 102, 38], ⟨347, true, (36449/250000)⟩⟩, ⟨.polynomial 63, [4, 27], ⟨58, true, (368941/500000)⟩⟩, ⟨.polynomial 94, [112, 21, 30], ⟨35, true, (491357/1000000)⟩⟩, ⟨.polynomial 65, [113, 6, 30], ⟨37, true, (390343/1000000)⟩⟩, ⟨.polynomial 66, [113, 111, 25], ⟨48, true, (382869/1000000)⟩⟩, ⟨.polynomial 67, [87, 7, 95], ⟨57, false, (186939/500000)⟩⟩, ⟨.polynomial 103, [24, 113, 52], ⟨18, true, (20611/62500)⟩⟩, ⟨.polynomial 104, [10, 114, 31], ⟨78, true, (20931/50000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (20931/50000)⟩, ⟨18, true, (20611/62500)⟩, ⟨57, false, (186939/500000)⟩, ⟨48, true, (382869/1000000)⟩, ⟨37, true, (390343/1000000)⟩, ⟨35, true, (491357/1000000)⟩, ⟨58, true, (368941/500000)⟩, ⟨347, true, (36449/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 104, [13, 11, 115], ⟨678, false, (68391/200000)⟩⟩, ⟨.polynomial 95, [116, 58, 32], ⟨89, true, (519359/1000000)⟩⟩, ⟨.polynomial 68, [30, 114, 108], ⟨123, true, (3053/10000)⟩⟩, ⟨.polynomial 69, [11, 20, 103], ⟨249, true, (460637/1000000)⟩⟩, ⟨.polynomial 71, [116, 115, 41], ⟨129, true, (348971/1000000)⟩⟩, ⟨.polynomial 1, [12, 112, 110], ⟨345, true, (82949/250000)⟩⟩, ⟨.polynomial 72, [13, 62, 106], ⟨349, true, (78811/200000)⟩⟩, ⟨.polynomial 3, [112, 109, 19], ⟨145, true, (34311/100000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (34311/100000)⟩, ⟨349, true, (78811/200000)⟩, ⟨345, true, (82949/250000)⟩, ⟨129, true, (348971/1000000)⟩, ⟨249, true, (460637/1000000)⟩, ⟨123, true, (3053/10000)⟩, ⟨89, true, (519359/1000000)⟩, ⟨678, false, (68391/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨145, true, (34311/100000)⟩, ⟨349, true, (78811/200000)⟩, ⟨345, true, (82949/250000)⟩, ⟨129, true, (348971/1000000)⟩, ⟨249, true, (460637/1000000)⟩, ⟨123, true, (3053/10000)⟩, ⟨89, true, (519359/1000000)⟩, ⟨678, false, (68391/200000)⟩, ⟨78, true, (20931/50000)⟩, ⟨18, true, (20611/62500)⟩, ⟨57, false, (186939/500000)⟩, ⟨48, true, (382869/1000000)⟩, ⟨37, true, (390343/1000000)⟩, ⟨35, true, (491357/1000000)⟩, ⟨58, true, (368941/500000)⟩, ⟨237, true, (4923/31250)⟩, ⟨67, true, (53699/500000)⟩, ⟨157, true, (15711/100000)⟩, ⟨78, false, (542353/1000000)⟩, ⟨17, true, (90223/500000)⟩, ⟨57, true, (13443/62500)⟩, ⟨47, false, (77827/250000)⟩, ⟨279, true, (206839/1000000)⟩, ⟨346, true, (203253/1000000)⟩, ⟨179, true, (178063/1000000)⟩, ⟨137, false, (66947/125000)⟩, ⟨569, true, (26803/250000)⟩, ⟨469, true, (375637/1000000)⟩, ⟨568, false, (149687/250000)⟩, ⟨156, true, (186009/1000000)⟩, ⟨356, false, (1871/4000)⟩, ⟨236, true, (1193/10000)⟩, ⟨56, false, (43613/125000)⟩, ⟨689, true, (279801/1000000)⟩, ⟨678, true, (109111/500000)⟩, ⟨456, true, (347883/1000000)⟩, ⟨567, true, (61817/500000)⟩, ⟨367, true, (37989/200000)⟩, ⟨356, true, (219323/1000000)⟩, ⟨169, true, (162971/1000000)⟩, ⟨135, false, (83573/125000)⟩, ⟨134, false, (659217/1000000)⟩, ⟨368, true, (37991/250000)⟩, ⟨28, true, (147879/1000000)⟩, ⟨138, false, (4227/6250)⟩, ⟨358, true, (92899/250000)⟩, ⟨128, true, (39443/100000)⟩, ⟨39, true, (431717/1000000)⟩, ⟨178, true, (204039/1000000)⟩, ⟨139, true, (74771/250000)⟩, ⟨59, true, (9799/100000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 55, 59, 61, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 128, 129] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 4, [77, 75, 24], ⟨149, true, (364063/1000000)⟩⟩, ⟨.polynomial 74, [18, 74, 49], ⟨158, true, (454149/1000000)⟩⟩, ⟨.polynomial 105, [38, 75, 36], ⟨568, true, (54357/125000)⟩⟩, ⟨.polynomial 6, [17, 94, 53, 12, 66], ⟨15, true, (28799/250000)⟩⟩, ⟨.polynomial 75, [24, 94, 18, 20, 22], ⟨56, true, (182999/1000000)⟩⟩, ⟨.polynomial 106, [24, 95, 14, 21, 23], ⟨16, true, (24061/250000)⟩⟩, ⟨.polynomial 8, [11, 90, 95, 91, 50], ⟨234, true, (6387/62500)⟩⟩, ⟨.polynomial 77, [0, 56, 12, 8, 48], ⟨239, true, (11443/50000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (11443/50000)⟩, ⟨234, true, (6387/62500)⟩, ⟨16, true, (24061/250000)⟩, ⟨56, true, (182999/1000000)⟩, ⟨15, true, (28799/250000)⟩, ⟨568, true, (54357/125000)⟩, ⟨158, true, (454149/1000000)⟩, ⟨149, true, (364063/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 9, [13, 53, 97, 91, 52], ⟨235, true, (22801/100000)⟩⟩, ⟨.polynomial 10, [97, 84, 13, 86, 63], ⟨247, true, (164019/1000000)⟩⟩, ⟨.polynomial 12, [95, 85, 11, 87, 64], ⟨347, true, (145863/1000000)⟩⟩, ⟨.polynomial 107, [24, 83, 61, 93, 21], ⟨359, true, (36649/250000)⟩⟩, ⟨.polynomial 15, [26, 90, 62, 91, 78], ⟨589, true, (112661/1000000)⟩⟩, ⟨.polynomial 78, [9, 0, 27, 87, 66], ⟨59, true, (98843/1000000)⟩⟩, ⟨.polynomial 16, [97, 87, 96, 12, 70], ⟨157, true, (157521/1000000)⟩⟩, ⟨.polynomial 19, [20, 14, 18, 100, 75], ⟨139, true, (75601/250000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (75601/250000)⟩, ⟨157, true, (157521/1000000)⟩, ⟨59, true, (98843/1000000)⟩, ⟨589, true, (112661/1000000)⟩, ⟨359, true, (36649/250000)⟩, ⟨347, true, (145863/1000000)⟩, ⟨247, true, (164019/1000000)⟩, ⟨235, true, (22801/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 108, [32, 58, 106, 53, 23], ⟨36, true, (19877/200000)⟩⟩, ⟨.polynomial 109, [109, 14, 107, 52, 49], ⟨468, true, (104319/500000)⟩⟩, ⟨.polynomial 96, [30, 91, 26, 100, 70], ⟨57, true, (2207/10000)⟩⟩, ⟨.polynomial 96, [31, 92, 27, 101, 29], ⟨378, true, (25153/125000)⟩⟩, ⟨.polynomial 96, [30, 72, 28, 102, 32], ⟨578, false, (22677/100000)⟩⟩, ⟨.polynomial 21, [64, 66, 35, 110, 80], ⟨38, true, (73669/500000)⟩⟩, ⟨.polynomial 97, [111, 20, 68, 67, 81], ⟨138, true, (225113/1000000)⟩⟩, ⟨.polynomial 22, [26, 95, 45, 97, 74], ⟨259, true, (75039/500000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (75039/500000)⟩, ⟨138, true, (225113/1000000)⟩, ⟨38, true, (73669/500000)⟩, ⟨578, false, (22677/100000)⟩, ⟨378, true, (25153/125000)⟩, ⟨57, true, (2207/10000)⟩, ⟨468, true, (104319/500000)⟩, ⟨36, true, (19877/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [23, 7, 8, 116, 25, 18, 65], ⟨69, true, (3877/25000)⟩⟩, ⟨.polynomial 28, [51, 68, 111, 39, 1, 115, 88], ⟨256, true, (112339/1000000)⟩⟩, ⟨.polynomial 98, [28, 113, 26, 57, 111, 0, 66], ⟨246, true, (180949/1000000)⟩⟩, ⟨.polynomial 99, [25, 58, 4, 1, 72, 114, 67], ⟨268, true, (3411/20000)⟩⟩, ⟨.polynomial 39, [110, 27, 100, 113, 16, 105, 83], ⟨379, true, (156927/1000000)⟩⟩, ⟨.polynomial 110, [25, 11, 27, 121, 38, 64, 94], ⟨146, true, (1291/6250)⟩⟩, ⟨.polynomial 40, [26, 106, 39, 110, 44, 107, 83], ⟨47, true, (133249/1000000)⟩⟩, ⟨.polynomial 100, [40, 106, 37, 108, 122, 107, 52], ⟨189, true, (70363/250000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (70363/250000)⟩, ⟨47, true, (133249/1000000)⟩, ⟨146, true, (1291/6250)⟩, ⟨379, true, (156927/1000000)⟩, ⟨268, true, (3411/20000)⟩, ⟨246, true, (180949/1000000)⟩, ⟨256, true, (112339/1000000)⟩, ⟨69, true, (3877/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 111, [126, 29, 121, 27, 10, 6, 62], ⟨28, true, (15823/100000)⟩⟩, ⟨.polynomial 85, [11, 105, 39, 115, 80, 106, 43], ⟨389, true, (34153/125000)⟩⟩, ⟨.polynomial 86, [27, 19, 122, 116, 39, 114, 75], ⟨257, true, (67239/500000)⟩⟩, ⟨.polynomial 41, [80, 29, 49, 116, 13, 64, 103], ⟨168, true, (37637/250000)⟩⟩, ⟨.polynomial 42, [115, 55, 50, 113, 47, 21, 102], ⟨178, true, (10559/50000)⟩⟩, ⟨.polynomial 43, [30, 76, 122, 123, 42, 64, 97], ⟨369, true, (98561/500000)⟩⟩, ⟨.polynomial 112, [131, 33, 12], ⟨25, true, (194169/500000)⟩⟩, ⟨.polynomial 113, [22, 131, 62], ⟨34, true, (197819/500000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (197819/500000)⟩, ⟨25, true, (194169/500000)⟩, ⟨369, true, (98561/500000)⟩, ⟨178, true, (10559/50000)⟩, ⟨168, true, (37637/250000)⟩, ⟨257, true, (67239/500000)⟩, ⟨389, true, (34153/125000)⟩, ⟨28, true, (15823/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨34, true, (197819/500000)⟩, ⟨25, true, (194169/500000)⟩, ⟨369, true, (98561/500000)⟩, ⟨178, true, (10559/50000)⟩, ⟨168, true, (37637/250000)⟩, ⟨257, true, (67239/500000)⟩, ⟨389, true, (34153/125000)⟩, ⟨28, true, (15823/100000)⟩, ⟨189, true, (70363/250000)⟩, ⟨47, true, (133249/1000000)⟩, ⟨146, true, (1291/6250)⟩, ⟨379, true, (156927/1000000)⟩, ⟨268, true, (3411/20000)⟩, ⟨246, true, (180949/1000000)⟩, ⟨69, true, (3877/25000)⟩, ⟨259, true, (75039/500000)⟩, ⟨38, true, (73669/500000)⟩, ⟨578, false, (22677/100000)⟩, ⟨378, true, (25153/125000)⟩, ⟨57, true, (2207/10000)⟩, ⟨468, true, (104319/500000)⟩, ⟨36, true, (19877/200000)⟩, ⟨139, true, (75601/250000)⟩, ⟨157, true, (157521/1000000)⟩, ⟨59, true, (98843/1000000)⟩, ⟨359, true, (36649/250000)⟩, ⟨347, true, (145863/1000000)⟩, ⟨247, true, (164019/1000000)⟩, ⟨235, true, (22801/100000)⟩, ⟨239, true, (11443/50000)⟩, ⟨234, true, (6387/62500)⟩, ⟨16, true, (24061/250000)⟩, ⟨56, true, (182999/1000000)⟩, ⟨149, true, (364063/1000000)⟩, ⟨129, true, (348971/1000000)⟩, ⟨123, true, (3053/10000)⟩, ⟨78, true, (20931/50000)⟩, ⟨58, true, (368941/500000)⟩, ⟨237, true, (4923/31250)⟩, ⟨67, true, (53699/500000)⟩, ⟨78, false, (542353/1000000)⟩, ⟨17, true, (90223/500000)⟩, ⟨279, true, (206839/1000000)⟩, ⟨137, false, (66947/125000)⟩, ⟨568, false, (149687/250000)⟩, ⟨689, true, (279801/1000000)⟩, ⟨367, true, (37989/200000)⟩, ⟨356, true, (219323/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 39, 43, 45, 48, 54, 55, 56, 58, 59, 62, 65, 68, 73, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 101, [21, 32, 47], ⟨35, true, (501707/1000000)⟩⟩, ⟨.polynomial 114, [22, 32, 79], ⟨13, true, (288629/1000000)⟩⟩, ⟨.polynomial 115, [23, 41, 48], ⟨37, true, (49591/125000)⟩⟩, ⟨.polynomial 44, [24, 17, 5], ⟨39, true, (451587/1000000)⟩⟩, ⟨.polynomial 45, [13, 23, 81], ⟨45, true, (446949/1000000)⟩⟩, ⟨.polynomial 46, [93, 91, 25], ⟨48, true, (197319/500000)⟩⟩, ⟨.polynomial 47, [68, 42, 76], ⟨57, false, (72921/200000)⟩⟩, ⟨.polynomial 48, [38, 93, 11], ⟨18, true, (21237/62500)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (21237/62500)⟩, ⟨57, false, (72921/200000)⟩, ⟨48, true, (197319/500000)⟩, ⟨45, true, (446949/1000000)⟩, ⟨39, true, (451587/1000000)⟩, ⟨37, true, (49591/125000)⟩, ⟨13, true, (288629/1000000)⟩, ⟨35, true, (501707/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 91, [94, 22, 53], ⟨89, true, (527881/1000000)⟩⟩, ⟨.polynomial 116, [22, 93, 19], ⟨124, true, (480509/1000000)⟩⟩, ⟨.polynomial 50, [37, 52, 82], ⟨249, true, (231929/500000)⟩⟩, ⟨.polynomial 92, [95, 23, 15], ⟨128, true, (207049/500000)⟩⟩, ⟨.polynomial 52, [38, 91, 89], ⟨345, true, (331863/1000000)⟩⟩, ⟨.polynomial 53, [39, 24, 85], ⟨349, true, (39579/100000)⟩⟩, ⟨.polynomial 54, [93, 32, 84], ⟨358, true, (48403/125000)⟩⟩, ⟨.polynomial 102, [58, 64, 18], ⟨138, false, (665281/1000000)⟩⟩]
def state45 : List Endpoint := [⟨138, false, (665281/1000000)⟩, ⟨358, true, (48403/125000)⟩, ⟨349, true, (39579/100000)⟩, ⟨345, true, (331863/1000000)⟩, ⟨128, true, (207049/500000)⟩, ⟨249, true, (231929/500000)⟩, ⟨124, true, (480509/1000000)⟩, ⟨89, true, (527881/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [93, 90, 39], ⟨145, true, (343521/1000000)⟩⟩, ⟨.polynomial 57, [40, 87, 20], ⟨158, true, (461701/1000000)⟩⟩, ⟨.polynomial 117, [59, 11], ⟨15, true, (116133/1000000)⟩⟩, ⟨.polynomial 93, [4, 63], ⟨368, true, (160587/1000000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (656479/1000000)⟩⟩, ⟨.polynomial 62, [8], ⟨135, false, (668137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [90, 35, 110, 111, 109, 56, 55], ⟨169, true, (32807/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 106, 37, 112, 22, 51, 48], ⟨356, true, (229087/1000000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (229087/1000000)⟩, ⟨169, true, (32807/200000)⟩, ⟨135, false, (668137/1000000)⟩, ⟨134, false, (656479/1000000)⟩, ⟨368, true, (160587/1000000)⟩, ⟨15, true, (116133/1000000)⟩, ⟨158, true, (461701/1000000)⟩, ⟨145, true, (343521/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [90, 107, 38, 113, 21, 62, 35], ⟨367, true, (49349/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [91, 108, 39, 114, 44, 30, 94], ⟨567, true, (126083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 104, 57, 47, 21, 13, 9], ⟨456, true, (174971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [91, 105, 58, 48, 64, 12, 9], ⟨568, true, (112053/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 106, 59, 49, 64, 46, 31], ⟨678, true, (58387/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [93, 107, 60, 50, 20, 35, 37], ⟨689, true, (38821/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [92, 2, 116, 62, 92], ⟨56, false, (335013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [93, 3, 117, 63, 25, 107], ⟨468, true, (105869/500000)⟩⟩]
def state47 : List Endpoint := [⟨468, true, (105869/500000)⟩, ⟨56, false, (335013/1000000)⟩, ⟨689, true, (38821/125000)⟩, ⟨678, true, (58387/250000)⟩, ⟨568, true, (112053/250000)⟩, ⟨456, true, (174971/500000)⟩, ⟨567, true, (126083/1000000)⟩, ⟨367, true, (49349/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [94, 102, 68, 51, 33, 88], ⟨257, false, (307777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [94, 37, 119, 64, 123, 68, 118], ⟨236, true, (7459/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [74, 5, 120, 73, 53, 71], ⟨56, true, (183961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [75, 6, 121, 74, 76, 27], ⟨16, true, (24557/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [76, 7, 122, 75, 101, 115, 21], ⟨356, false, (7177/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [77, 8, 123, 76, 18, 60, 19], ⟨156, true, (9583/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [78, 9, 124, 77, 100, 55], ⟨568, false, (147837/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [98, 117, 123, 5, 28, 25, 72], ⟨469, true, (191353/500000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (191353/500000)⟩, ⟨568, false, (147837/250000)⟩, ⟨156, true, (9583/50000)⟩, ⟨356, false, (7177/15625)⟩, ⟨16, true, (24557/250000)⟩, ⟨56, true, (183961/1000000)⟩, ⟨236, true, (7459/62500)⟩, ⟨257, false, (307777/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨469, true, (191353/500000)⟩, ⟨568, false, (147837/250000)⟩, ⟨156, true, (9583/50000)⟩, ⟨356, false, (7177/15625)⟩, ⟨16, true, (24557/250000)⟩, ⟨56, true, (183961/1000000)⟩, ⟨236, true, (7459/62500)⟩, ⟨257, false, (307777/1000000)⟩, ⟨468, true, (105869/500000)⟩, ⟨56, false, (335013/1000000)⟩, ⟨689, true, (38821/125000)⟩, ⟨678, true, (58387/250000)⟩, ⟨456, true, (174971/500000)⟩, ⟨567, true, (126083/1000000)⟩, ⟨367, true, (49349/250000)⟩, ⟨356, true, (229087/1000000)⟩, ⟨169, true, (32807/200000)⟩, ⟨135, false, (668137/1000000)⟩, ⟨134, false, (656479/1000000)⟩, ⟨368, true, (160587/1000000)⟩, ⟨15, true, (116133/1000000)⟩, ⟨158, true, (461701/1000000)⟩, ⟨138, false, (665281/1000000)⟩, ⟨358, true, (48403/125000)⟩, ⟨349, true, (39579/100000)⟩, ⟨128, true, (207049/500000)⟩, ⟨249, true, (231929/500000)⟩, ⟨124, true, (480509/1000000)⟩, ⟨89, true, (527881/1000000)⟩, ⟨18, true, (21237/62500)⟩, ⟨48, true, (197319/500000)⟩, ⟨39, true, (451587/1000000)⟩, ⟨13, true, (288629/1000000)⟩, ⟨34, true, (197819/500000)⟩, ⟨178, true, (10559/50000)⟩, ⟨168, true, (37637/250000)⟩, ⟨257, true, (67239/500000)⟩, ⟨28, true, (15823/100000)⟩, ⟨379, true, (156927/1000000)⟩, ⟨69, true, (3877/25000)⟩, ⟨259, true, (75039/500000)⟩, ⟨38, true, (73669/500000)⟩, ⟨378, true, (25153/125000)⟩, ⟨57, true, (2207/10000)⟩, ⟨36, true, (19877/200000)⟩, ⟨139, true, (75601/250000)⟩, ⟨59, true, (98843/1000000)⟩, ⟨359, true, (36649/250000)⟩, ⟨347, true, (145863/1000000)⟩, ⟨247, true, (164019/1000000)⟩, ⟨239, true, (11443/50000)⟩, ⟨234, true, (6387/62500)⟩, ⟨149, true, (364063/1000000)⟩, ⟨129, true, (348971/1000000)⟩, ⟨123, true, (3053/10000)⟩, ⟨58, true, (368941/500000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 38, 40, 43, 44, 45, 47, 51, 54, 55, 56, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 73, 74, 75, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 86, 92, 6, 40, 47, 79], ⟨569, true, (6793/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [67, 86, 37, 50, 55, 19, 18], ⟨137, false, (534663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [68, 87, 38, 51, 55, 54, 81], ⟨179, true, (180329/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 19, 94, 95, 54, 93, 27], ⟨346, true, (40999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [66, 89, 91, 52, 54, 30, 44], ⟨279, true, (215107/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [66, 83, 47, 92, 38, 76, 35], ⟨47, false, (153463/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [67, 84, 48, 93, 38, 26, 35], ⟨17, true, (93029/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [68, 85, 49, 94, 48, 77], ⟨78, false, (108179/200000)⟩⟩]
def state49 : List Endpoint := [⟨78, false, (108179/200000)⟩, ⟨17, true, (93029/500000)⟩, ⟨47, false, (153463/500000)⟩, ⟨279, true, (215107/1000000)⟩, ⟨346, true, (40999/200000)⟩, ⟨179, true, (180329/1000000)⟩, ⟨137, false, (534663/1000000)⟩, ⟨569, true, (6793/62500)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [69, 86, 50, 95, 39, 54, 36], ⟨79, true, (118417/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [70, 87, 51, 96, 97, 30], ⟨157, true, (79427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [70, 0, 92, 95, 106, 15, 14], ⟨67, true, (108913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [71, 1, 93, 96, 41, 66, 40], ⟨78, true, (13161/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [71, 9, 92, 94, 63, 66, 62], ⟨237, true, (40003/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [72, 10, 93, 95, 40, 39], ⟨247, true, (165577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [73, 11, 94, 96, 104, 38], ⟨347, true, (146167/1000000)⟩⟩, ⟨.polynomial 63, [4, 28], ⟨58, true, (370923/500000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (370923/500000)⟩, ⟨347, true, (146167/1000000)⟩, ⟨247, true, (165577/1000000)⟩, ⟨237, true, (40003/250000)⟩, ⟨78, true, (13161/31250)⟩, ⟨67, true, (108913/1000000)⟩, ⟨157, true, (79427/500000)⟩, ⟨79, true, (118417/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [60, 21, 31], ⟨35, true, (512433/1000000)⟩⟩, ⟨.polynomial 118, [61, 21, 103], ⟨13, true, (290613/1000000)⟩⟩, ⟨.polynomial 65, [62, 7, 32], ⟨37, true, (202847/500000)⟩⟩, ⟨.polynomial 66, [115, 113, 27], ⟨48, true, (198869/500000)⟩⟩, ⟨.polynomial 67, [90, 8, 98], ⟨57, false, (362073/1000000)⟩⟩, ⟨.polynomial 103, [25, 115, 56], ⟨18, true, (21361/62500)⟩⟩, ⟨.polynomial 104, [11, 116, 33], ⟨78, true, (435461/1000000)⟩⟩, ⟨.polynomial 104, [15, 12, 117], ⟨678, false, (169491/500000)⟩⟩]
def state51 : List Endpoint := [⟨678, false, (169491/500000)⟩, ⟨78, true, (435461/1000000)⟩, ⟨18, true, (21361/62500)⟩, ⟨57, false, (362073/1000000)⟩, ⟨48, true, (198869/500000)⟩, ⟨37, true, (202847/500000)⟩, ⟨13, true, (290613/1000000)⟩, ⟨35, true, (512433/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 95, [118, 63, 34], ⟨89, true, (69831/125000)⟩⟩, ⟨.polynomial 68, [31, 117, 111], ⟨123, true, (4771/15625)⟩⟩, ⟨.polynomial 69, [12, 21, 106], ⟨249, true, (118421/250000)⟩⟩, ⟨.polynomial 71, [119, 118, 43], ⟨129, true, (70007/200000)⟩⟩, ⟨.polynomial 1, [13, 115, 113], ⟨345, true, (332167/1000000)⟩⟩, ⟨.polynomial 72, [14, 67, 109], ⟨349, true, (198047/500000)⟩⟩, ⟨.polynomial 3, [115, 112, 20], ⟨145, true, (172427/500000)⟩⟩, ⟨.polynomial 4, [113, 111, 28], ⟨149, true, (366329/1000000)⟩⟩]
def state52 : List Endpoint := [⟨149, true, (366329/1000000)⟩, ⟨145, true, (172427/500000)⟩, ⟨349, true, (198047/500000)⟩, ⟨345, true, (332167/1000000)⟩, ⟨129, true, (70007/200000)⟩, ⟨249, true, (118421/250000)⟩, ⟨123, true, (4771/15625)⟩, ⟨89, true, (69831/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨149, true, (366329/1000000)⟩, ⟨145, true, (172427/500000)⟩, ⟨349, true, (198047/500000)⟩, ⟨345, true, (332167/1000000)⟩, ⟨129, true, (70007/200000)⟩, ⟨249, true, (118421/250000)⟩, ⟨123, true, (4771/15625)⟩, ⟨89, true, (69831/125000)⟩, ⟨678, false, (169491/500000)⟩, ⟨78, true, (435461/1000000)⟩, ⟨18, true, (21361/62500)⟩, ⟨57, false, (362073/1000000)⟩, ⟨48, true, (198869/500000)⟩, ⟨37, true, (202847/500000)⟩, ⟨13, true, (290613/1000000)⟩, ⟨35, true, (512433/1000000)⟩, ⟨58, true, (370923/500000)⟩, ⟨237, true, (40003/250000)⟩, ⟨67, true, (108913/1000000)⟩, ⟨157, true, (79427/500000)⟩, ⟨79, true, (118417/500000)⟩, ⟨78, false, (108179/200000)⟩, ⟨17, true, (93029/500000)⟩, ⟨47, false, (153463/500000)⟩, ⟨279, true, (215107/1000000)⟩, ⟨346, true, (40999/200000)⟩, ⟨137, false, (534663/1000000)⟩, ⟨569, true, (6793/62500)⟩, ⟨469, true, (191353/500000)⟩, ⟨568, false, (147837/250000)⟩, ⟨156, true, (9583/50000)⟩, ⟨356, false, (7177/15625)⟩, ⟨236, true, (7459/62500)⟩, ⟨257, false, (307777/1000000)⟩, ⟨56, false, (335013/1000000)⟩, ⟨689, true, (38821/125000)⟩, ⟨678, true, (58387/250000)⟩, ⟨456, true, (174971/500000)⟩, ⟨567, true, (126083/1000000)⟩, ⟨367, true, (49349/250000)⟩, ⟨356, true, (229087/1000000)⟩, ⟨169, true, (32807/200000)⟩, ⟨135, false, (668137/1000000)⟩, ⟨134, false, (656479/1000000)⟩, ⟨368, true, (160587/1000000)⟩, ⟨138, false, (665281/1000000)⟩, ⟨358, true, (48403/125000)⟩, ⟨128, true, (207049/500000)⟩, ⟨124, true, (480509/1000000)⟩, ⟨39, true, (451587/1000000)⟩, ⟨178, true, (10559/50000)⟩, ⟨28, true, (15823/100000)⟩, ⟨57, true, (2207/10000)⟩, ⟨139, true, (75601/250000)⟩, ⟨59, true, (98843/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 57, 59, 63, 66, 69, 75, 77, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [19, 76, 50], ⟨158, true, (231517/500000)⟩⟩, ⟨.polynomial 105, [39, 77, 37], ⟨568, true, (452631/1000000)⟩⟩, ⟨.polynomial 6, [18, 95, 56, 12, 68], ⟨15, true, (117291/1000000)⟩⟩, ⟨.polynomial 75, [55, 95, 19, 21, 24], ⟨56, true, (93661/500000)⟩⟩, ⟨.polynomial 106, [26, 96, 14, 22, 25], ⟨16, true, (100809/1000000)⟩⟩, ⟨.polynomial 8, [11, 92, 96, 93, 50], ⟨234, true, (51947/500000)⟩⟩, ⟨.polynomial 77, [0, 59, 12, 8, 49], ⟨239, true, (232091/1000000)⟩⟩, ⟨.polynomial 9, [13, 53, 98, 93, 52], ⟨235, true, (23899/100000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (23899/100000)⟩, ⟨239, true, (232091/1000000)⟩, ⟨234, true, (51947/500000)⟩, ⟨16, true, (100809/1000000)⟩, ⟨56, true, (93661/500000)⟩, ⟨15, true, (117291/1000000)⟩, ⟨568, true, (452631/1000000)⟩, ⟨158, true, (231517/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 10, [56, 86, 13, 88, 66], ⟨247, true, (1673/10000)⟩⟩, ⟨.polynomial 12, [97, 87, 11, 89, 67], ⟨347, true, (7311/50000)⟩⟩, ⟨.polynomial 107, [25, 85, 64, 95, 21], ⟨359, true, (9813/62500)⟩⟩, ⟨.polynomial 15, [27, 92, 65, 93, 80], ⟨589, true, (11331/100000)⟩⟩, ⟨.polynomial 78, [9, 0, 28, 89, 69], ⟨59, true, (99667/1000000)⟩⟩, ⟨.polynomial 16, [99, 89, 98, 12, 73], ⟨157, true, (159089/1000000)⟩⟩, ⟨.polynomial 19, [20, 14, 18, 102, 78], ⟨139, true, (303749/1000000)⟩⟩, ⟨.polynomial 108, [33, 59, 107, 54, 23], ⟨36, true, (105751/1000000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (105751/1000000)⟩, ⟨139, true, (303749/1000000)⟩, ⟨157, true, (159089/1000000)⟩, ⟨59, true, (99667/1000000)⟩, ⟨589, true, (11331/100000)⟩, ⟨359, true, (9813/62500)⟩, ⟨347, true, (7311/50000)⟩, ⟨247, true, (1673/10000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 109, [110, 14, 108, 53, 50], ⟨468, true, (44559/200000)⟩⟩, ⟨.polynomial 119, [101, 15, 61, 47, 48], ⟨168, true, (3173/20000)⟩⟩, ⟨.polynomial 96, [31, 94, 27, 103, 74], ⟨57, true, (229483/1000000)⟩⟩, ⟨.polynomial 96, [32, 95, 28, 104, 30], ⟨378, true, (108027/500000)⟩⟩, ⟨.polynomial 96, [31, 76, 29, 105, 33], ⟨578, false, (204409/1000000)⟩⟩, ⟨.polynomial 120, [34, 96, 41, 106, 32], ⟨379, true, (41259/250000)⟩⟩, ⟨.polynomial 21, [73, 68, 38, 113, 85], ⟨38, true, (9707/62500)⟩⟩, ⟨.polynomial 97, [114, 22, 70, 69, 86], ⟨138, true, (7579/31250)⟩⟩]
def state55 : List Endpoint := [⟨138, true, (7579/31250)⟩, ⟨38, true, (9707/62500)⟩, ⟨379, true, (41259/250000)⟩, ⟨578, false, (204409/1000000)⟩, ⟨378, true, (108027/500000)⟩, ⟨57, true, (229483/1000000)⟩, ⟨168, true, (3173/20000)⟩, ⟨468, true, (44559/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 22, [28, 99, 48, 101, 79], ⟨259, true, (152597/1000000)⟩⟩, ⟨.polynomial 79, [25, 9, 10, 119, 27, 20, 68], ⟨69, true, (81433/500000)⟩⟩, ⟨.polynomial 28, [53, 77, 115, 42, 1, 118, 92], ⟨256, true, (358/3125)⟩⟩, ⟨.polynomial 98, [30, 117, 28, 59, 115, 0, 69], ⟨246, true, (2858/15625)⟩⟩, ⟨.polynomial 99, [27, 60, 4, 1, 74, 118, 70], ⟨268, true, (178191/1000000)⟩⟩, ⟨.polynomial 110, [26, 12, 28, 123, 39, 66, 97], ⟨146, true, (26933/125000)⟩⟩, ⟨.polynomial 121, [45, 110, 27, 20, 44, 113, 72], ⟨47, true, (137447/1000000)⟩⟩, ⟨.polynomial 100, [41, 109, 38, 111, 124, 110, 54], ⟨189, true, (75253/250000)⟩⟩]
def state56 : List Endpoint := [⟨189, true, (75253/250000)⟩, ⟨47, true, (137447/1000000)⟩, ⟨146, true, (26933/125000)⟩, ⟨268, true, (178191/1000000)⟩, ⟨246, true, (2858/15625)⟩, ⟨256, true, (358/3125)⟩, ⟨69, true, (81433/500000)⟩, ⟨259, true, (152597/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨189, true, (75253/250000)⟩, ⟨47, true, (137447/1000000)⟩, ⟨146, true, (26933/125000)⟩, ⟨268, true, (178191/1000000)⟩, ⟨246, true, (2858/15625)⟩, ⟨256, true, (358/3125)⟩, ⟨69, true, (81433/500000)⟩, ⟨259, true, (152597/1000000)⟩, ⟨38, true, (9707/62500)⟩, ⟨379, true, (41259/250000)⟩, ⟨578, false, (204409/1000000)⟩, ⟨378, true, (108027/500000)⟩, ⟨57, true, (229483/1000000)⟩, ⟨168, true, (3173/20000)⟩, ⟨468, true, (44559/200000)⟩, ⟨36, true, (105751/1000000)⟩, ⟨157, true, (159089/1000000)⟩, ⟨59, true, (99667/1000000)⟩, ⟨359, true, (9813/62500)⟩, ⟨347, true, (7311/50000)⟩, ⟨247, true, (1673/10000)⟩, ⟨235, true, (23899/100000)⟩, ⟨239, true, (232091/1000000)⟩, ⟨234, true, (51947/500000)⟩, ⟨16, true, (100809/1000000)⟩, ⟨56, true, (93661/500000)⟩, ⟨568, true, (452631/1000000)⟩, ⟨149, true, (366329/1000000)⟩, ⟨129, true, (70007/200000)⟩, ⟨123, true, (4771/15625)⟩, ⟨89, true, (69831/125000)⟩, ⟨78, true, (435461/1000000)⟩, ⟨57, false, (362073/1000000)⟩, ⟨48, true, (198869/500000)⟩, ⟨58, true, (370923/500000)⟩, ⟨237, true, (40003/250000)⟩, ⟨67, true, (108913/1000000)⟩, ⟨78, false, (108179/200000)⟩, ⟨17, true, (93029/500000)⟩, ⟨279, true, (215107/1000000)⟩, ⟨346, true, (40999/200000)⟩, ⟨137, false, (534663/1000000)⟩, ⟨469, true, (191353/500000)⟩, ⟨568, false, (147837/250000)⟩, ⟨356, false, (7177/15625)⟩, ⟨257, false, (307777/1000000)⟩, ⟨689, true, (38821/125000)⟩, ⟨367, true, (49349/250000)⟩, ⟨356, true, (229087/1000000)⟩, ⟨169, true, (32807/200000)⟩, ⟨134, false, (656479/1000000)⟩, ⟨128, true, (207049/500000)⟩, ⟨124, true, (480509/1000000)⟩, ⟨39, true, (451587/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 38, 39, 41, 43, 44, 48, 49, 50, 53, 54, 56, 57, 58, 60, 61, 63, 65, 67, 71, 72, 73, 75, 79, 80, 81, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 111, [93, 26, 88, 25, 8, 5, 44], ⟨28, true, (168307/1000000)⟩⟩, ⟨.polynomial 85, [9, 74, 31, 83, 54, 75, 33], ⟨389, true, (479/1600)⟩⟩, ⟨.polynomial 86, [25, 18, 54, 84, 31, 82, 52], ⟨257, true, (27301/200000)⟩⟩, ⟨.polynomial 122, [32, 77, 54, 85, 91, 19, 48], ⟨138, true, (132731/500000)⟩⟩, ⟨.polynomial 42, [83, 42, 38, 82, 37, 20, 71], ⟨178, true, (216769/1000000)⟩⟩, ⟨.polynomial 43, [28, 54, 90, 91, 34, 47, 67], ⟨369, true, (200059/1000000)⟩⟩, ⟨.polynomial 113, [21, 97, 46], ⟨34, true, (201873/500000)⟩⟩, ⟨.polynomial 101, [22, 32, 55], ⟨35, true, (6527/12500)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (6527/12500)⟩, ⟨34, true, (201873/500000)⟩, ⟨369, true, (200059/1000000)⟩, ⟨178, true, (216769/1000000)⟩, ⟨138, true, (132731/500000)⟩, ⟨257, true, (27301/200000)⟩, ⟨389, true, (479/1600)⟩, ⟨28, true, (168307/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 114, [23, 32, 89], ⟨13, true, (7489/25000)⟩⟩, ⟨.polynomial 115, [24, 45, 56], ⟨37, true, (20603/50000)⟩⟩, ⟨.polynomial 44, [25, 16, 4], ⟨39, true, (117169/250000)⟩⟩, ⟨.polynomial 45, [12, 23, 91], ⟨45, true, (45993/100000)⟩⟩, ⟨.polynomial 46, [103, 101, 26], ⟨48, true, (81759/200000)⟩⟩, ⟨.polynomial 47, [79, 44, 87], ⟨57, false, (86941/250000)⟩⟩, ⟨.polynomial 47, [26, 45, 88], ⟨58, true, (94743/125000)⟩⟩, ⟨.polynomial 48, [39, 104, 28], ⟨18, true, (352459/1000000)⟩⟩]
def state58 : List Endpoint := [⟨18, true, (352459/1000000)⟩, ⟨58, true, (94743/125000)⟩, ⟨57, false, (86941/250000)⟩, ⟨48, true, (81759/200000)⟩, ⟨45, true, (45993/100000)⟩, ⟨39, true, (117169/250000)⟩, ⟨37, true, (20603/50000)⟩, ⟨13, true, (7489/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 91, [105, 22, 62], ⟨89, true, (283217/500000)⟩⟩, ⟨.polynomial 116, [21, 104, 19], ⟨124, true, (30711/62500)⟩⟩, ⟨.polynomial 50, [38, 57, 94], ⟨249, true, (475407/1000000)⟩⟩, ⟨.polynomial 52, [38, 101, 99], ⟨345, true, (16611/50000)⟩⟩, ⟨.polynomial 53, [39, 29, 96], ⟨349, true, (12633/31250)⟩⟩, ⟨.polynomial 54, [103, 32, 95], ⟨358, true, (201027/500000)⟩⟩, ⟨.polynomial 102, [63, 77, 17], ⟨138, false, (658779/1000000)⟩⟩, ⟨.polynomial 55, [103, 101, 39], ⟨145, true, (345089/1000000)⟩⟩]
def state59 : List Endpoint := [⟨145, true, (345089/1000000)⟩, ⟨138, false, (658779/1000000)⟩, ⟨358, true, (201027/500000)⟩, ⟨349, true, (12633/31250)⟩, ⟨345, true, (16611/50000)⟩, ⟨249, true, (475407/1000000)⟩, ⟨124, true, (30711/62500)⟩, ⟨89, true, (283217/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [40, 98, 19], ⟨158, true, (234429/500000)⟩⟩, ⟨.polynomial 117, [63, 11], ⟨15, true, (15351/125000)⟩⟩, ⟨.polynomial 93, [4, 69], ⟨368, true, (33929/200000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (654911/1000000)⟩⟩, ⟨.polynomial 62, [8], ⟨135, false, (33389/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [101, 33, 120, 121, 119, 57, 56], ⟨169, true, (164483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [100, 116, 36, 122, 22, 51, 48], ⟨356, true, (242499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [101, 117, 37, 123, 21, 66, 40], ⟨367, true, (203213/1000000)⟩⟩]
def state60 : List Endpoint := [⟨367, true, (203213/1000000)⟩, ⟨356, true, (242499/1000000)⟩, ⟨169, true, (164483/1000000)⟩, ⟨135, false, (33389/50000)⟩, ⟨134, false, (654911/1000000)⟩, ⟨368, true, (33929/200000)⟩, ⟨15, true, (15351/125000)⟩, ⟨158, true, (234429/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [102, 118, 38, 124, 44, 29, 105], ⟨567, true, (128739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [101, 114, 57, 48, 21, 13, 9], ⟨456, true, (352397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [102, 115, 58, 49, 19, 12, 9], ⟨568, true, (46327/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [103, 116, 59, 50, 66, 46, 30], ⟨678, true, (24727/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [104, 117, 60, 51, 19, 34, 36], ⟨689, true, (67499/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [104, 117, 49, 38, 28, 9, 8], ⟨137, false, (1666/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [105, 118, 50, 39, 128, 65, 113], ⟨179, true, (5747/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [105, 4, 128, 64, 105], ⟨56, false, (63991/200000)⟩⟩]
def state61 : List Endpoint := [⟨56, false, (63991/200000)⟩, ⟨179, true, (5747/31250)⟩, ⟨137, false, (1666/3125)⟩, ⟨689, true, (67499/200000)⟩, ⟨678, true, (24727/100000)⟩, ⟨568, true, (46327/100000)⟩, ⟨456, true, (352397/1000000)⟩, ⟨567, true, (128739/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨56, false, (63991/200000)⟩, ⟨179, true, (5747/31250)⟩, ⟨137, false, (1666/3125)⟩, ⟨689, true, (67499/200000)⟩, ⟨678, true, (24727/100000)⟩, ⟨568, true, (46327/100000)⟩, ⟨456, true, (352397/1000000)⟩, ⟨567, true, (128739/1000000)⟩, ⟨367, true, (203213/1000000)⟩, ⟨356, true, (242499/1000000)⟩, ⟨169, true, (164483/1000000)⟩, ⟨135, false, (33389/50000)⟩, ⟨134, false, (654911/1000000)⟩, ⟨368, true, (33929/200000)⟩, ⟨15, true, (15351/125000)⟩, ⟨158, true, (234429/500000)⟩, ⟨138, false, (658779/1000000)⟩, ⟨358, true, (201027/500000)⟩, ⟨349, true, (12633/31250)⟩, ⟨249, true, (475407/1000000)⟩, ⟨124, true, (30711/62500)⟩, ⟨89, true, (283217/500000)⟩, ⟨18, true, (352459/1000000)⟩, ⟨58, true, (94743/125000)⟩, ⟨57, false, (86941/250000)⟩, ⟨48, true, (81759/200000)⟩, ⟨39, true, (117169/250000)⟩, ⟨13, true, (7489/25000)⟩, ⟨34, true, (201873/500000)⟩, ⟨369, true, (200059/1000000)⟩, ⟨178, true, (216769/1000000)⟩, ⟨138, true, (132731/500000)⟩, ⟨28, true, (168307/1000000)⟩, ⟨47, true, (137447/1000000)⟩, ⟨268, true, (178191/1000000)⟩, ⟨246, true, (2858/15625)⟩, ⟨256, true, (358/3125)⟩, ⟨69, true, (81433/500000)⟩, ⟨259, true, (152597/1000000)⟩, ⟨38, true, (9707/62500)⟩, ⟨379, true, (41259/250000)⟩, ⟨578, false, (204409/1000000)⟩, ⟨57, true, (229483/1000000)⟩, ⟨168, true, (3173/20000)⟩, ⟨36, true, (105751/1000000)⟩, ⟨157, true, (159089/1000000)⟩, ⟨59, true, (99667/1000000)⟩, ⟨359, true, (9813/62500)⟩, ⟨347, true, (7311/50000)⟩, ⟨235, true, (23899/100000)⟩, ⟨239, true, (232091/1000000)⟩, ⟨234, true, (51947/500000)⟩, ⟨16, true, (100809/1000000)⟩, ⟨56, true, (93661/500000)⟩, ⟨149, true, (366329/1000000)⟩, ⟨123, true, (4771/15625)⟩, ⟨78, true, (435461/1000000)⟩, ⟨67, true, (108913/1000000)⟩, ⟨78, false, (108179/200000)⟩, ⟨17, true, (93029/500000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 69, 71, 76, 77, 78, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [72, 5, 94, 53, 25, 84], ⟨468, true, (45201/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [73, 80, 57, 43, 98, 50, 94], ⟨237, true, (165553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [74, 81, 58, 44, 41, 19], ⟨378, true, (108147/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 46, 97, 55, 100, 58, 96], ⟨236, true, (2387/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [62, 8, 98, 61, 46, 27], ⟨56, true, (96037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [63, 9, 99, 62, 64, 27], ⟨16, true, (1287/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [64, 10, 100, 63, 81, 93, 23], ⟨356, false, (451683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [65, 11, 101, 64, 21, 52, 22], ⟨156, true, (7949/40000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (7949/40000)⟩, ⟨356, false, (451683/1000000)⟩, ⟨16, true, (1287/12500)⟩, ⟨56, true, (96037/500000)⟩, ⟨236, true, (2387/20000)⟩, ⟨378, true, (108147/500000)⟩, ⟨237, true, (165553/1000000)⟩, ⟨468, true, (45201/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [66, 12, 102, 65, 32, 87], ⟨567, false, (9961/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [67, 13, 103, 66, 81, 50], ⟨568, false, (584281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 96, 102, 6, 29, 28, 64], ⟨469, true, (387167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 97, 103, 7, 49, 58, 91], ⟨569, true, (110521/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [78, 22, 103, 104, 63, 102, 30], ⟨346, true, (51881/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 98, 100, 61, 9, 48, 49], ⟨267, true, (31669/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [79, 99, 101, 62, 64, 33, 52], ⟨279, true, (5481/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [79, 94, 12, 102, 43, 88, 40], ⟨47, false, (75749/250000)⟩⟩]
def state63 : List Endpoint := [⟨47, false, (75749/250000)⟩, ⟨279, true, (5481/25000)⟩, ⟨267, true, (31669/250000)⟩, ⟨346, true, (51881/250000)⟩, ⟨569, true, (110521/1000000)⟩, ⟨469, true, (387167/1000000)⟩, ⟨568, false, (584281/1000000)⟩, ⟨567, false, (9961/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [80, 95, 13, 103, 43, 30, 38], ⟨17, true, (194541/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [81, 96, 14, 104, 56, 89], ⟨78, false, (16859/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [82, 97, 15, 105, 44, 64, 39], ⟨79, true, (247189/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [83, 98, 16, 106, 107, 34], ⟨157, true, (160117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [83, 0, 103, 105, 116, 15, 14], ⟨67, true, (55519/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [84, 1, 104, 106, 46, 44, 43], ⟨78, true, (43559/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [84, 23, 103, 105, 112, 40], ⟨347, true, (147651/1000000)⟩⟩, ⟨.polynomial 0, [67, 119, 10], ⟨34, true, (16251/40000)⟩⟩]
def state64 : List Endpoint := [⟨34, true, (16251/40000)⟩, ⟨347, true, (147651/1000000)⟩, ⟨78, true, (43559/100000)⟩, ⟨67, true, (55519/500000)⟩, ⟨157, true, (160117/1000000)⟩, ⟨79, true, (247189/1000000)⟩, ⟨78, false, (16859/31250)⟩, ⟨17, true, (194541/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨34, true, (16251/40000)⟩, ⟨347, true, (147651/1000000)⟩, ⟨78, true, (43559/100000)⟩, ⟨67, true, (55519/500000)⟩, ⟨157, true, (160117/1000000)⟩, ⟨79, true, (247189/1000000)⟩, ⟨78, false, (16859/31250)⟩, ⟨17, true, (194541/1000000)⟩, ⟨47, false, (75749/250000)⟩, ⟨279, true, (5481/25000)⟩, ⟨267, true, (31669/250000)⟩, ⟨569, true, (110521/1000000)⟩, ⟨469, true, (387167/1000000)⟩, ⟨568, false, (584281/1000000)⟩, ⟨567, false, (9961/50000)⟩, ⟨156, true, (7949/40000)⟩, ⟨356, false, (451683/1000000)⟩, ⟨16, true, (1287/12500)⟩, ⟨56, true, (96037/500000)⟩, ⟨236, true, (2387/20000)⟩, ⟨378, true, (108147/500000)⟩, ⟨237, true, (165553/1000000)⟩, ⟨468, true, (45201/200000)⟩, ⟨56, false, (63991/200000)⟩, ⟨179, true, (5747/31250)⟩, ⟨137, false, (1666/3125)⟩, ⟨689, true, (67499/200000)⟩, ⟨678, true, (24727/100000)⟩, ⟨456, true, (352397/1000000)⟩, ⟨567, true, (128739/1000000)⟩, ⟨367, true, (203213/1000000)⟩, ⟨356, true, (242499/1000000)⟩, ⟨169, true, (164483/1000000)⟩, ⟨135, false, (33389/50000)⟩, ⟨134, false, (654911/1000000)⟩, ⟨368, true, (33929/200000)⟩, ⟨15, true, (15351/125000)⟩, ⟨138, false, (658779/1000000)⟩, ⟨124, true, (30711/62500)⟩, ⟨369, true, (200059/1000000)⟩, ⟨178, true, (216769/1000000)⟩, ⟨138, true, (132731/500000)⟩, ⟨28, true, (168307/1000000)⟩, ⟨47, true, (137447/1000000)⟩, ⟨268, true, (178191/1000000)⟩, ⟨69, true, (81433/500000)⟩, ⟨379, true, (41259/250000)⟩, ⟨57, true, (229483/1000000)⟩, ⟨168, true, (3173/20000)⟩, ⟨36, true, (105751/1000000)⟩, ⟨359, true, (9813/62500)⟩, ⟨179, false, (344423/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 44, 53, 54, 55, 56, 57, 58, 61, 64, 66, 67, 68, 71, 84, 85, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 94, [49, 18, 31], ⟨35, true, (135081/250000)⟩⟩, ⟨.polynomial 118, [50, 18, 75], ⟨13, true, (301711/1000000)⟩⟩, ⟨.polynomial 65, [51, 5, 32], ⟨37, true, (210001/500000)⟩⟩, ⟨.polynomial 66, [87, 85, 25], ⟨48, true, (82401/200000)⟩⟩, ⟨.polynomial 67, [51, 6, 71], ⟨58, true, (758073/1000000)⟩⟩, ⟨.polynomial 67, [65, 7, 72], ⟨57, false, (69527/200000)⟩⟩, ⟨.polynomial 103, [23, 88, 54], ⟨18, true, (35461/100000)⟩⟩, ⟨.polynomial 104, [10, 89, 34], ⟨78, true, (112827/250000)⟩⟩]
def state65 : List Endpoint := [⟨78, true, (112827/250000)⟩, ⟨18, true, (35461/100000)⟩, ⟨57, false, (69527/200000)⟩, ⟨58, true, (758073/1000000)⟩, ⟨48, true, (82401/200000)⟩, ⟨37, true, (210001/500000)⟩, ⟨13, true, (301711/1000000)⟩, ⟨35, true, (135081/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 104, [14, 11, 90], ⟨678, false, (6709/20000)⟩⟩, ⟨.polynomial 95, [91, 54, 35], ⟨89, true, (593361/1000000)⟩⟩, ⟨.polynomial 68, [29, 90, 84], ⟨123, true, (6107/20000)⟩⟩, ⟨.polynomial 71, [91, 90, 43], ⟨129, true, (350483/1000000)⟩⟩, ⟨.polynomial 72, [13, 58, 81], ⟨349, true, (405687/1000000)⟩⟩, ⟨.polynomial 2, [88, 33, 80], ⟨358, true, (201147/500000)⟩⟩, ⟨.polynomial 4, [85, 83, 38], ⟨149, true, (23119/62500)⟩⟩, ⟨.polynomial 74, [19, 82, 55], ⟨158, true, (234943/500000)⟩⟩]
def state66 : List Endpoint := [⟨158, true, (234943/500000)⟩, ⟨149, true, (23119/62500)⟩, ⟨358, true, (201147/500000)⟩, ⟨349, true, (405687/1000000)⟩, ⟨129, true, (350483/1000000)⟩, ⟨123, true, (6107/20000)⟩, ⟨89, true, (593361/1000000)⟩, ⟨678, false, (6709/20000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 105, [45, 83, 43], ⟨568, true, (469009/1000000)⟩⟩, ⟨.polynomial 75, [64, 99, 12, 20, 23], ⟨56, true, (97793/500000)⟩⟩, ⟨.polynomial 106, [25, 100, 11, 21, 24], ⟨16, true, (53261/500000)⟩⟩, ⟨.polynomial 8, [8, 96, 100, 97, 56], ⟨234, true, (2623/25000)⟩⟩, ⟨.polynomial 9, [9, 6, 101, 96, 57], ⟨235, true, (124169/500000)⟩⟩, ⟨.polynomial 123, [20, 89, 57, 71, 54], ⟨59, true, (26031/250000)⟩⟩, ⟨.polynomial 107, [21, 88, 0, 97, 16], ⟨359, true, (172403/1000000)⟩⟩, ⟨.polynomial 16, [99, 90, 98, 7, 77], ⟨157, true, (80149/500000)⟩⟩]
def state67 : List Endpoint := [⟨157, true, (80149/500000)⟩, ⟨359, true, (172403/1000000)⟩, ⟨59, true, (26031/250000)⟩, ⟨235, true, (124169/500000)⟩, ⟨234, true, (2623/25000)⟩, ⟨16, true, (53261/500000)⟩, ⟨56, true, (97793/500000)⟩, ⟨568, true, (469009/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 19, [13, 9, 12, 102, 80], ⟨139, true, (152613/500000)⟩⟩, ⟨.polynomial 124, [28, 69, 107, 35, 16], ⟨26, true, (47051/500000)⟩⟩, ⟨.polynomial 108, [29, 61, 108, 56, 17], ⟨36, true, (112493/1000000)⟩⟩, ⟨.polynomial 109, [111, 10, 109, 55, 50], ⟨468, true, (119377/500000)⟩⟩, ⟨.polynomial 119, [102, 11, 63, 43, 44], ⟨168, true, (34241/200000)⟩⟩, ⟨.polynomial 125, [26, 102, 72, 104, 23], ⟨347, true, (149129/1000000)⟩⟩, ⟨.polynomial 96, [27, 97, 22, 105, 82], ⟨57, true, (23771/100000)⟩⟩, ⟨.polynomial 96, [28, 98, 23, 106, 25], ⟨378, true, (116547/500000)⟩⟩]
def state68 : List Endpoint := [⟨378, true, (116547/500000)⟩, ⟨57, true, (23771/100000)⟩, ⟨347, true, (149129/1000000)⟩, ⟨168, true, (34241/200000)⟩, ⟨468, true, (119377/500000)⟩, ⟨36, true, (112493/1000000)⟩, ⟨26, true, (47051/500000)⟩, ⟨139, true, (152613/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 120, [29, 98, 37, 107, 26], ⟨379, true, (22311/125000)⟩⟩, ⟨.polynomial 21, [75, 19, 28, 114, 88], ⟨38, true, (41197/250000)⟩⟩, ⟨.polynomial 22, [22, 100, 43, 102, 85], ⟨259, true, (76917/500000)⟩⟩, ⟨.polynomial 79, [20, 8, 10, 119, 22, 16, 69], ⟨69, true, (86433/500000)⟩⟩, ⟨.polynomial 28, [47, 78, 115, 31, 1, 118, 94], ⟨256, true, (1844/15625)⟩⟩, ⟨.polynomial 99, [21, 56, 78, 0, 23, 117, 70], ⟨268, true, (93461/500000)⟩⟩, ⟨.polynomial 126, [81, 73, 108, 11, 34, 68, 44], ⟨346, true, (108903/500000)⟩⟩, ⟨.polynomial 121, [38, 110, 75, 9, 37, 112, 72], ⟨47, true, (144693/1000000)⟩⟩]
def state69 : List Endpoint := [⟨47, true, (144693/1000000)⟩, ⟨346, true, (108903/500000)⟩, ⟨268, true, (93461/500000)⟩, ⟨256, true, (1844/15625)⟩, ⟨69, true, (86433/500000)⟩, ⟨259, true, (76917/500000)⟩, ⟨38, true, (41197/250000)⟩, ⟨379, true, (22311/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨47, true, (144693/1000000)⟩, ⟨346, true, (108903/500000)⟩, ⟨268, true, (93461/500000)⟩, ⟨256, true, (1844/15625)⟩, ⟨69, true, (86433/500000)⟩, ⟨259, true, (76917/500000)⟩, ⟨38, true, (41197/250000)⟩, ⟨379, true, (22311/125000)⟩, ⟨378, true, (116547/500000)⟩, ⟨57, true, (23771/100000)⟩, ⟨168, true, (34241/200000)⟩, ⟨468, true, (119377/500000)⟩, ⟨36, true, (112493/1000000)⟩, ⟨26, true, (47051/500000)⟩, ⟨157, true, (80149/500000)⟩, ⟨359, true, (172403/1000000)⟩, ⟨59, true, (26031/250000)⟩, ⟨235, true, (124169/500000)⟩, ⟨234, true, (2623/25000)⟩, ⟨16, true, (53261/500000)⟩, ⟨56, true, (97793/500000)⟩, ⟨568, true, (469009/1000000)⟩, ⟨149, true, (23119/62500)⟩, ⟨358, true, (201147/500000)⟩, ⟨129, true, (350483/1000000)⟩, ⟨123, true, (6107/20000)⟩, ⟨89, true, (593361/1000000)⟩, ⟨78, true, (112827/250000)⟩, ⟨18, true, (35461/100000)⟩, ⟨58, true, (758073/1000000)⟩, ⟨48, true, (82401/200000)⟩, ⟨37, true, (210001/500000)⟩, ⟨34, true, (16251/40000)⟩, ⟨67, true, (55519/500000)⟩, ⟨79, true, (247189/1000000)⟩, ⟨78, false, (16859/31250)⟩, ⟨17, true, (194541/1000000)⟩, ⟨47, false, (75749/250000)⟩, ⟨267, true, (31669/250000)⟩, ⟨469, true, (387167/1000000)⟩, ⟨568, false, (584281/1000000)⟩, ⟨567, false, (9961/50000)⟩, ⟨356, false, (451683/1000000)⟩, ⟨237, true, (165553/1000000)⟩, ⟨179, true, (5747/31250)⟩, ⟨137, false, (1666/3125)⟩, ⟨689, true, (67499/200000)⟩, ⟨367, true, (203213/1000000)⟩, ⟨356, true, (242499/1000000)⟩, ⟨169, true, (164483/1000000)⟩, ⟨134, false, (654911/1000000)⟩, ⟨368, true, (33929/200000)⟩, ⟨124, true, (30711/62500)⟩, ⟨369, true, (200059/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 40, 43, 45, 46, 47, 48, 50, 52, 53, 54, 56, 61, 64, 65, 66, 70, 71, 72, 74, 75, 78, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 100, [28, 71, 26, 73, 84, 72, 37], ⟨189, true, (31951/100000)⟩⟩, ⟨.polynomial 111, [87, 22, 83, 21, 7, 4, 43], ⟨28, true, (179893/1000000)⟩⟩, ⟨.polynomial 86, [20, 16, 54, 79, 27, 77, 52], ⟨257, true, (69409/500000)⟩⟩, ⟨.polynomial 127, [54, 71, 49, 80, 56, 72, 44], ⟨389, true, (66027/200000)⟩⟩, ⟨.polynomial 128, [36, 73, 4, 27, 35, 78, 66], ⟨347, true, (15413/100000)⟩⟩, ⟨.polynomial 42, [79, 41, 34, 78, 35, 19, 68], ⟨178, true, (224111/1000000)⟩⟩, ⟨.polynomial 43, [24, 55, 85, 86, 31, 45, 64], ⟨369, true, (201869/1000000)⟩⟩, ⟨.polynomial 112, [20, 27, 10], ⟨25, true, (50963/125000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (50963/125000)⟩, ⟨369, true, (201869/1000000)⟩, ⟨178, true, (224111/1000000)⟩, ⟨347, true, (15413/100000)⟩, ⟨389, true, (66027/200000)⟩, ⟨257, true, (69409/500000)⟩, ⟨28, true, (179893/1000000)⟩, ⟨189, true, (31951/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 129, [21, 41, 46], ⟨27, true, (41477/125000)⟩⟩, ⟨.polynomial 113, [21, 94, 10], ⟨34, true, (423299/1000000)⟩⟩, ⟨.polynomial 101, [22, 30, 58], ⟨35, true, (275289/500000)⟩⟩, ⟨.polynomial 114, [23, 30, 87], ⟨13, true, (62403/200000)⟩⟩, ⟨.polynomial 115, [24, 45, 59], ⟨37, true, (53343/125000)⟩⟩, ⟨.polynomial 45, [13, 22, 88], ⟨45, true, (475403/1000000)⟩⟩, ⟨.polynomial 46, [99, 97, 25], ⟨48, true, (212377/500000)⟩⟩, ⟨.polynomial 47, [77, 42, 84], ⟨57, false, (331917/1000000)⟩⟩]
def state71 : List Endpoint := [⟨57, false, (331917/1000000)⟩, ⟨48, true, (212377/500000)⟩, ⟨45, true, (475403/1000000)⟩, ⟨37, true, (53343/125000)⟩, ⟨13, true, (62403/200000)⟩, ⟨35, true, (275289/500000)⟩, ⟨34, true, (423299/1000000)⟩, ⟨27, true, (41477/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 47, [25, 43, 85], ⟨58, true, (391009/500000)⟩⟩, ⟨.polynomial 48, [36, 100, 27], ⟨18, true, (370727/1000000)⟩⟩, ⟨.polynomial 91, [101, 22, 64], ⟨89, true, (603361/1000000)⟩⟩, ⟨.polynomial 52, [14, 96, 94], ⟨345, true, (34013/100000)⟩⟩, ⟨.polynomial 53, [15, 27, 91], ⟨349, true, (212809/500000)⟩⟩, ⟨.polynomial 54, [98, 29, 90], ⟨358, true, (209547/500000)⟩⟩, ⟨.polynomial 102, [67, 76, 16], ⟨138, false, (324947/500000)⟩⟩, ⟨.polynomial 55, [98, 96, 37], ⟨145, true, (173149/500000)⟩⟩]
def state72 : List Endpoint := [⟨145, true, (173149/500000)⟩, ⟨138, false, (324947/500000)⟩, ⟨358, true, (209547/500000)⟩, ⟨349, true, (212809/500000)⟩, ⟨345, true, (34013/100000)⟩, ⟨89, true, (603361/1000000)⟩, ⟨18, true, (370727/1000000)⟩, ⟨58, true, (391009/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 57, [38, 93, 18], ⟨158, true, (477409/1000000)⟩⟩, ⟨.polynomial 117, [61, 9], ⟨15, true, (131421/1000000)⟩⟩, ⟨.polynomial 93, [4, 66], ⟨368, true, (17973/100000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (326851/500000)⟩⟩, ⟨.polynomial 62, [8], ⟨135, false, (65987/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [96, 32, 49, 42, 113, 53, 99], ⟨169, true, (33197/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 110, 34, 43, 19, 47, 45], ⟨356, true, (10387/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [97, 111, 35, 44, 18, 74, 38], ⟨367, true, (42329/200000)⟩⟩]
def state73 : List Endpoint := [⟨367, true, (42329/200000)⟩, ⟨356, true, (10387/40000)⟩, ⟨169, true, (33197/200000)⟩, ⟨135, false, (65987/100000)⟩, ⟨134, false, (326851/500000)⟩, ⟨368, true, (17973/100000)⟩, ⟨15, true, (131421/1000000)⟩, ⟨158, true, (477409/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨367, true, (42329/200000)⟩, ⟨356, true, (10387/40000)⟩, ⟨169, true, (33197/200000)⟩, ⟨135, false, (65987/100000)⟩, ⟨134, false, (326851/500000)⟩, ⟨368, true, (17973/100000)⟩, ⟨15, true, (131421/1000000)⟩, ⟨158, true, (477409/1000000)⟩, ⟨145, true, (173149/500000)⟩, ⟨138, false, (324947/500000)⟩, ⟨358, true, (209547/500000)⟩, ⟨349, true, (212809/500000)⟩, ⟨345, true, (34013/100000)⟩, ⟨89, true, (603361/1000000)⟩, ⟨18, true, (370727/1000000)⟩, ⟨58, true, (391009/500000)⟩, ⟨57, false, (331917/1000000)⟩, ⟨48, true, (212377/500000)⟩, ⟨45, true, (475403/1000000)⟩, ⟨13, true, (62403/200000)⟩, ⟨34, true, (423299/1000000)⟩, ⟨27, true, (41477/125000)⟩, ⟨25, true, (50963/125000)⟩, ⟨369, true, (201869/1000000)⟩, ⟨178, true, (224111/1000000)⟩, ⟨389, true, (66027/200000)⟩, ⟨257, true, (69409/500000)⟩, ⟨28, true, (179893/1000000)⟩, ⟨189, true, (31951/100000)⟩, ⟨47, true, (144693/1000000)⟩, ⟨268, true, (93461/500000)⟩, ⟨256, true, (1844/15625)⟩, ⟨69, true, (86433/500000)⟩, ⟨259, true, (76917/500000)⟩, ⟨38, true, (41197/250000)⟩, ⟨379, true, (22311/125000)⟩, ⟨378, true, (116547/500000)⟩, ⟨57, true, (23771/100000)⟩, ⟨168, true, (34241/200000)⟩, ⟨36, true, (112493/1000000)⟩, ⟨26, true, (47051/500000)⟩, ⟨157, true, (80149/500000)⟩, ⟨359, true, (172403/1000000)⟩, ⟨59, true, (26031/250000)⟩, ⟨16, true, (53261/500000)⟩, ⟨56, true, (97793/500000)⟩, ⟨149, true, (23119/62500)⟩, ⟨123, true, (6107/20000)⟩, ⟨78, true, (112827/250000)⟩, ⟨67, true, (55519/500000)⟩, ⟨79, true, (247189/1000000)⟩, ⟨78, false, (16859/31250)⟩, ⟨17, true, (194541/1000000)⟩, ⟨179, true, (5747/31250)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 51, 52, 54, 57, 59, 65, 66, 67, 68, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 78, 32, 40, 37, 26, 67], ⟨567, true, (13163/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 75, 45, 40, 19, 13, 9], ⟨456, true, (180181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 76, 46, 41, 17, 12, 9], ⟨568, true, (240269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 47, 42, 51, 39, 27], ⟨678, true, (10311/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 78, 48, 43, 54, 39, 57], ⟨679, true, (37831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 79, 49, 44, 18, 30, 33], ⟨689, true, (361471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 79, 43, 35, 88, 52, 75], ⟨179, true, (37679/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [69, 4, 88, 52, 69], ⟨56, false, (302687/1000000)⟩⟩]
def state74 : List Endpoint := [⟨56, false, (302687/1000000)⟩, ⟨179, true, (37679/200000)⟩, ⟨689, true, (361471/1000000)⟩, ⟨679, true, (37831/200000)⟩, ⟨678, true, (10311/40000)⟩, ⟨568, true, (240269/500000)⟩, ⟨456, true, (180181/500000)⟩, ⟨567, true, (13163/100000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [70, 5, 89, 53, 25, 80], ⟨468, true, (242813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [71, 77, 57, 46, 31, 66], ⟨257, false, (274433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [72, 78, 58, 47, 44, 20], ⟨378, true, (58337/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 49, 92, 55, 95, 58, 91], ⟨236, true, (119351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [63, 8, 93, 61, 33, 39], ⟨26, true, (47113/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [64, 9, 94, 62, 50, 28], ⟨56, true, (201933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [65, 10, 95, 63, 66, 28], ⟨16, true, (109839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [66, 11, 96, 64, 80, 90, 25], ⟨356, false, (442039/1000000)⟩⟩]
def state75 : List Endpoint := [⟨356, false, (442039/1000000)⟩, ⟨16, true, (109839/1000000)⟩, ⟨56, true, (201933/1000000)⟩, ⟨26, true, (47113/500000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨378, true, (58337/250000)⟩, ⟨257, false, (274433/1000000)⟩, ⟨468, true, (242813/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [67, 12, 97, 65, 22, 57, 23], ⟨156, true, (20761/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [68, 13, 98, 66, 33, 85], ⟨567, false, (187243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [77, 92, 97, 6, 51, 60, 87], ⟨569, true, (56439/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [75, 87, 8, 94, 39, 82, 36], ⟨47, false, (37091/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [76, 88, 9, 95, 39, 26, 34], ⟨17, true, (205537/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [77, 89, 10, 96, 55, 83], ⟨78, false, (107563/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [78, 90, 11, 97, 10, 53, 52], ⟨267, true, (65207/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [79, 91, 12, 98, 99, 30], ⟨157, true, (80813/500000)⟩⟩]
def state76 : List Endpoint := [⟨157, true, (80813/500000)⟩, ⟨267, true, (65207/500000)⟩, ⟨78, false, (107563/200000)⟩, ⟨17, true, (205537/1000000)⟩, ⟨47, false, (37091/125000)⟩, ⟨569, true, (56439/500000)⟩, ⟨567, false, (187243/1000000)⟩, ⟨156, true, (20761/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨157, true, (80813/500000)⟩, ⟨267, true, (65207/500000)⟩, ⟨78, false, (107563/200000)⟩, ⟨17, true, (205537/1000000)⟩, ⟨47, false, (37091/125000)⟩, ⟨569, true, (56439/500000)⟩, ⟨567, false, (187243/1000000)⟩, ⟨156, true, (20761/100000)⟩, ⟨356, false, (442039/1000000)⟩, ⟨16, true, (109839/1000000)⟩, ⟨56, true, (201933/1000000)⟩, ⟨26, true, (47113/500000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨378, true, (58337/250000)⟩, ⟨257, false, (274433/1000000)⟩, ⟨468, true, (242813/1000000)⟩, ⟨56, false, (302687/1000000)⟩, ⟨179, true, (37679/200000)⟩, ⟨689, true, (361471/1000000)⟩, ⟨679, true, (37831/200000)⟩, ⟨678, true, (10311/40000)⟩, ⟨456, true, (180181/500000)⟩, ⟨567, true, (13163/100000)⟩, ⟨367, true, (42329/200000)⟩, ⟨356, true, (10387/40000)⟩, ⟨169, true, (33197/200000)⟩, ⟨135, false, (65987/100000)⟩, ⟨134, false, (326851/500000)⟩, ⟨368, true, (17973/100000)⟩, ⟨15, true, (131421/1000000)⟩, ⟨138, false, (324947/500000)⟩, ⟨349, true, (212809/500000)⟩, ⟨18, true, (370727/1000000)⟩, ⟨58, true, (391009/500000)⟩, ⟨48, true, (212377/500000)⟩, ⟨369, true, (201869/1000000)⟩, ⟨178, true, (224111/1000000)⟩, ⟨257, true, (69409/500000)⟩, ⟨28, true, (179893/1000000)⟩, ⟨47, true, (144693/1000000)⟩, ⟨268, true, (93461/500000)⟩, ⟨256, true, (1844/15625)⟩, ⟨69, true, (86433/500000)⟩, ⟨57, true, (23771/100000)⟩, ⟨168, true, (34241/200000)⟩, ⟨36, true, (112493/1000000)⟩, ⟨359, true, (172403/1000000)⟩, ⟨59, true, (26031/250000)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 38, 39, 41, 47, 48, 50, 51, 53, 54, 55, 56, 61, 62, 63, 66, 67, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 0, 63, 65, 75, 10, 9], ⟨67, true, (7113/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 1, 64, 66, 35, 34, 33], ⟨78, true, (227153/500000)⟩⟩, ⟨.polynomial 130, [13, 12, 43], ⟨25, true, (16567/40000)⟩⟩, ⟨.polynomial 94, [48, 13, 27], ⟨35, true, (574101/1000000)⟩⟩, ⟨.polynomial 118, [49, 13, 70], ⟨13, true, (78833/250000)⟩⟩, ⟨.polynomial 65, [50, 4, 28], ⟨37, true, (218973/500000)⟩⟩, ⟨.polynomial 66, [81, 79, 21], ⟨48, true, (428813/1000000)⟩⟩, ⟨.polynomial 67, [50, 5, 67], ⟨58, true, (98127/125000)⟩⟩]
def state77 : List Endpoint := [⟨58, true, (98127/125000)⟩, ⟨48, true, (428813/1000000)⟩, ⟨37, true, (218973/500000)⟩, ⟨13, true, (78833/250000)⟩, ⟨35, true, (574101/1000000)⟩, ⟨25, true, (16567/40000)⟩, ⟨78, true, (227153/500000)⟩, ⟨67, true, (7113/62500)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 67, [62, 6, 68], ⟨57, false, (328919/1000000)⟩⟩, ⟨.polynomial 103, [18, 82, 53], ⟨18, true, (93511/250000)⟩⟩, ⟨.polynomial 104, [9, 83, 30], ⟨78, true, (464583/1000000)⟩⟩, ⟨.polynomial 104, [13, 10, 84], ⟨678, false, (331007/1000000)⟩⟩, ⟨.polynomial 95, [85, 54, 30], ⟨89, true, (627337/1000000)⟩⟩, ⟨.polynomial 68, [25, 84, 79], ⟨123, true, (305351/1000000)⟩⟩, ⟨.polynomial 71, [85, 84, 39], ⟨129, true, (70397/200000)⟩⟩, ⟨.polynomial 2, [82, 28, 75], ⟨358, true, (104837/250000)⟩⟩]
def state78 : List Endpoint := [⟨358, true, (104837/250000)⟩, ⟨129, true, (70397/200000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨89, true, (627337/1000000)⟩, ⟨678, false, (331007/1000000)⟩, ⟨78, true, (464583/1000000)⟩, ⟨18, true, (93511/250000)⟩, ⟨57, false, (328919/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 4, [79, 78, 33], ⟨149, true, (74879/200000)⟩⟩, ⟨.polynomial 74, [17, 77, 53], ⟨158, true, (478737/1000000)⟩⟩, ⟨.polynomial 105, [40, 78, 38], ⟨568, true, (96481/200000)⟩⟩, ⟨.polynomial 75, [62, 92, 11, 18, 21], ⟨56, true, (207223/1000000)⟩⟩, ⟨.polynomial 106, [23, 93, 10, 19, 22], ⟨16, true, (114693/1000000)⟩⟩, ⟨.polynomial 9, [7, 5, 93, 89, 51], ⟨235, true, (129873/500000)⟩⟩, ⟨.polynomial 131, [19, 81, 69, 59, 13], ⟨259, true, (3221/20000)⟩⟩, ⟨.polynomial 123, [19, 84, 52, 69, 49], ⟨59, true, (7203/62500)⟩⟩]
def state79 : List Endpoint := [⟨59, true, (7203/62500)⟩, ⟨259, true, (3221/20000)⟩, ⟨235, true, (129873/500000)⟩, ⟨16, true, (114693/1000000)⟩, ⟨56, true, (207223/1000000)⟩, ⟨568, true, (96481/200000)⟩, ⟨158, true, (478737/1000000)⟩, ⟨149, true, (74879/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 107, [20, 83, 0, 91, 15], ⟨359, true, (194909/1000000)⟩⟩, ⟨.polynomial 16, [93, 85, 92, 7, 75], ⟨157, true, (161861/1000000)⟩⟩, ⟨.polynomial 19, [12, 9, 11, 95, 78], ⟨139, true, (307551/1000000)⟩⟩, ⟨.polynomial 124, [26, 67, 100, 28, 15], ⟨26, true, (100909/1000000)⟩⟩, ⟨.polynomial 108, [27, 56, 101, 51, 16], ⟨36, true, (121259/1000000)⟩⟩, ⟨.polynomial 109, [104, 10, 102, 50, 45], ⟨468, true, (129469/500000)⟩⟩, ⟨.polynomial 119, [96, 11, 58, 37, 38], ⟨168, true, (37181/200000)⟩⟩, ⟨.polynomial 125, [25, 96, 70, 98, 22], ⟨347, true, (164737/1000000)⟩⟩]
def state80 : List Endpoint := [⟨347, true, (164737/1000000)⟩, ⟨168, true, (37181/200000)⟩, ⟨468, true, (129469/500000)⟩, ⟨36, true, (121259/1000000)⟩, ⟨26, true, (100909/1000000)⟩, ⟨139, true, (307551/1000000)⟩, ⟨157, true, (161861/1000000)⟩, ⟨359, true, (194909/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨347, true, (164737/1000000)⟩, ⟨168, true, (37181/200000)⟩, ⟨468, true, (129469/500000)⟩, ⟨36, true, (121259/1000000)⟩, ⟨26, true, (100909/1000000)⟩, ⟨139, true, (307551/1000000)⟩, ⟨157, true, (161861/1000000)⟩, ⟨359, true, (194909/1000000)⟩, ⟨259, true, (3221/20000)⟩, ⟨235, true, (129873/500000)⟩, ⟨16, true, (114693/1000000)⟩, ⟨56, true, (207223/1000000)⟩, ⟨568, true, (96481/200000)⟩, ⟨149, true, (74879/200000)⟩, ⟨358, true, (104837/250000)⟩, ⟨89, true, (627337/1000000)⟩, ⟨678, false, (331007/1000000)⟩, ⟨78, true, (464583/1000000)⟩, ⟨18, true, (93511/250000)⟩, ⟨57, false, (328919/1000000)⟩, ⟨58, true, (98127/125000)⟩, ⟨48, true, (428813/1000000)⟩, ⟨37, true, (218973/500000)⟩, ⟨13, true, (78833/250000)⟩, ⟨35, true, (574101/1000000)⟩, ⟨67, true, (7113/62500)⟩, ⟨17, true, (205537/1000000)⟩, ⟨47, false, (37091/125000)⟩, ⟨569, true, (56439/500000)⟩, ⟨567, false, (187243/1000000)⟩, ⟨356, false, (442039/1000000)⟩, ⟨257, false, (274433/1000000)⟩, ⟨689, true, (361471/1000000)⟩, ⟨679, true, (37831/200000)⟩, ⟨367, true, (42329/200000)⟩, ⟨356, true, (10387/40000)⟩, ⟨135, false, (65987/100000)⟩, ⟨134, false, (326851/500000)⟩, ⟨368, true, (17973/100000)⟩, ⟨15, true, (131421/1000000)⟩, ⟨349, true, (212809/500000)⟩, ⟨369, true, (201869/1000000)⟩, ⟨28, true, (179893/1000000)⟩, ⟨47, true, (144693/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 35, 36, 37, 38, 40, 46, 50, 51, 55, 56, 58, 59, 60, 61, 63, 67, 70, 71, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 96, [22, 55, 17, 61, 44], ⟨57, true, (246227/1000000)⟩⟩, ⟨.polynomial 96, [23, 56, 18, 62, 20], ⟨378, true, (51037/200000)⟩⟩, ⟨.polynomial 96, [21, 46, 19, 63, 24], ⟨578, false, (31473/200000)⟩⟩, ⟨.polynomial 132, [64, 36, 37, 57, 32], ⟨379, true, (199069/1000000)⟩⟩, ⟨.polynomial 21, [46, 18, 24, 68, 51], ⟨38, true, (176991/1000000)⟩⟩, ⟨.polynomial 133, [26, 60, 22, 63, 54], ⟨478, true, (47411/500000)⟩⟩, ⟨.polynomial 134, [40, 27, 4, 73, 44, 49, 22], ⟨34, true, (106111/250000)⟩⟩, ⟨.polynomial 79, [20, 10, 12, 74, 47, 17, 44], ⟨69, true, (93939/500000)⟩⟩]
def state81 : List Endpoint := [⟨69, true, (93939/500000)⟩, ⟨34, true, (106111/250000)⟩, ⟨478, true, (47411/500000)⟩, ⟨38, true, (176991/1000000)⟩, ⟨379, true, (199069/1000000)⟩, ⟨578, false, (31473/200000)⟩, ⟨378, true, (51037/200000)⟩, ⟨57, true, (246227/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 28, [36, 50, 71, 28, 16, 73, 56], ⟨256, true, (123587/1000000)⟩⟩, ⟨.polynomial 135, [8, 73, 64, 77, 26, 18, 58], ⟨237, true, (43431/250000)⟩⟩, ⟨.polynomial 121, [34, 67, 49, 10, 33, 69, 46], ⟨47, true, (158163/1000000)⟩⟩, ⟨.polynomial 100, [29, 67, 26, 68, 77, 5, 38], ⟨189, true, (34357/100000)⟩⟩, ⟨.polynomial 111, [80, 24, 76, 23, 7, 3, 42], ⟨28, true, (194573/1000000)⟩⟩, ⟨.polynomial 136, [81, 68, 77, 12, 0, 74, 44], ⟨38, true, (90447/500000)⟩⟩, ⟨.polynomial 127, [52, 68, 46, 75, 55, 69, 43], ⟨389, true, (92267/250000)⟩⟩, ⟨.polynomial 128, [8, 70, 4, 29, 37, 73, 64], ⟨347, true, (83613/500000)⟩⟩]
def state82 : List Endpoint := [⟨347, true, (83613/500000)⟩, ⟨389, true, (92267/250000)⟩, ⟨38, true, (90447/500000)⟩, ⟨28, true, (194573/1000000)⟩, ⟨189, true, (34357/100000)⟩, ⟨47, true, (158163/1000000)⟩, ⟨237, true, (43431/250000)⟩, ⟨256, true, (123587/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨347, true, (83613/500000)⟩, ⟨389, true, (92267/250000)⟩, ⟨38, true, (90447/500000)⟩, ⟨189, true, (34357/100000)⟩, ⟨47, true, (158163/1000000)⟩, ⟨237, true, (43431/250000)⟩, ⟨69, true, (93939/500000)⟩, ⟨379, true, (199069/1000000)⟩, ⟨578, false, (31473/200000)⟩, ⟨378, true, (51037/200000)⟩, ⟨57, true, (246227/1000000)⟩, ⟨168, true, (37181/200000)⟩, ⟨468, true, (129469/500000)⟩, ⟨36, true, (121259/1000000)⟩, ⟨26, true, (100909/1000000)⟩, ⟨157, true, (161861/1000000)⟩, ⟨359, true, (194909/1000000)⟩, ⟨235, true, (129873/500000)⟩, ⟨16, true, (114693/1000000)⟩, ⟨56, true, (207223/1000000)⟩, ⟨78, true, (464583/1000000)⟩, ⟨58, true, (98127/125000)⟩, ⟨48, true, (428813/1000000)⟩, ⟨67, true, (7113/62500)⟩, ⟨17, true, (205537/1000000)⟩, ⟨689, true, (361471/1000000)⟩, ⟨367, true, (42329/200000)⟩, ⟨356, true, (10387/40000)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 6, 8, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 33, 36, 37, 41, 42, 48, 50, 51, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 42, [41, 24, 21, 40, 22, 15, 33], ⟨178, true, (2341/10000)⟩⟩, ⟨.polynomial 101, [14, 20, 28], ⟨35, true, (588157/1000000)⟩⟩, ⟨.polynomial 114, [15, 20, 45], ⟨13, true, (41119/125000)⟩⟩, ⟨.polynomial 115, [16, 26, 29], ⟨37, true, (55839/125000)⟩⟩, ⟨.polynomial 45, [8, 14, 46], ⟨45, true, (49739/100000)⟩⟩, ⟨.polynomial 46, [54, 52, 17], ⟨48, true, (222469/500000)⟩⟩, ⟨.polynomial 90, [25, 38, 53], ⟨568, false, (288001/500000)⟩⟩, ⟨.polynomial 47, [39, 27, 45], ⟨57, false, (159321/500000)⟩⟩]
def state83 : List Endpoint := [⟨57, false, (159321/500000)⟩, ⟨568, false, (288001/500000)⟩, ⟨48, true, (222469/500000)⟩, ⟨45, true, (49739/100000)⟩, ⟨37, true, (55839/125000)⟩, ⟨13, true, (41119/125000)⟩, ⟨35, true, (588157/1000000)⟩, ⟨178, true, (2341/10000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 47, [18, 40, 46], ⟨78, false, (268499/500000)⟩⟩, ⟨.polynomial 47, [19, 29, 47], ⟨58, true, (80381/100000)⟩⟩, ⟨.polynomial 48, [28, 57, 21], ⟨18, true, (196799/500000)⟩⟩, ⟨.polynomial 91, [58, 17, 36], ⟨89, true, (642349/1000000)⟩⟩, ⟨.polynomial 52, [12, 56, 54], ⟨345, true, (176613/500000)⟩⟩, ⟨.polynomial 54, [57, 22, 51], ⟨358, true, (88237/200000)⟩⟩, ⟨.polynomial 55, [56, 54, 29], ⟨145, true, (347861/1000000)⟩⟩, ⟨.polynomial 57, [30, 53, 14], ⟨158, true, (488961/1000000)⟩⟩]
def state84 : List Endpoint := [⟨158, true, (488961/1000000)⟩, ⟨145, true, (347861/1000000)⟩, ⟨358, true, (88237/200000)⟩, ⟨345, true, (176613/500000)⟩, ⟨89, true, (642349/1000000)⟩, ⟨18, true, (196799/500000)⟩, ⟨58, true, (80381/100000)⟩, ⟨78, false, (268499/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 117, [40, 8], ⟨15, true, (35379/250000)⟩⟩, ⟨.polynomial 93, [3, 10], ⟨368, true, (96387/500000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (652139/1000000)⟩⟩, ⟨.polynomial 62, [6], ⟨135, false, (323387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 66, 26, 34, 18, 37, 36], ⟨356, true, (141503/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 67, 27, 35, 17, 26, 28], ⟨367, true, (224221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 65, 40, 35, 17, 9, 7], ⟨456, true, (73999/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 66, 41, 36, 13, 9, 7], ⟨568, true, (250709/500000)⟩⟩]
def state85 : List Endpoint := [⟨568, true, (250709/500000)⟩, ⟨456, true, (73999/200000)⟩, ⟨367, true, (224221/1000000)⟩, ⟨356, true, (141503/500000)⟩, ⟨135, false, (323387/500000)⟩, ⟨134, false, (652139/1000000)⟩, ⟨368, true, (96387/500000)⟩, ⟨15, true, (35379/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 67, 42, 37, 44, 33, 23], ⟨678, true, (270457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 68, 43, 38, 13, 26, 28], ⟨689, true, (19519/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [59, 68, 36, 30, 23, 7, 6], ⟨137, false, (129669/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 3, 74, 46, 59], ⟨56, false, (281807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [60, 4, 75, 47, 22, 69], ⟨468, true, (52897/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [20, 4, 76, 52, 39, 19], ⟨56, true, (212997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [21, 5, 77, 53, 54, 19], ⟨16, true, (29753/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [22, 6, 78, 54, 66, 75, 17], ⟨356, false, (42867/100000)⟩⟩]
def state86 : List Endpoint := [⟨356, false, (42867/100000)⟩, ⟨16, true, (29753/250000)⟩, ⟨56, true, (212997/1000000)⟩, ⟨468, true, (52897/200000)⟩, ⟨56, false, (281807/1000000)⟩, ⟨137, false, (129669/250000)⟩, ⟨689, true, (19519/50000)⟩, ⟨678, true, (270457/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨356, false, (42867/100000)⟩, ⟨16, true, (29753/250000)⟩, ⟨56, true, (212997/1000000)⟩, ⟨468, true, (52897/200000)⟩, ⟨56, false, (281807/1000000)⟩, ⟨137, false, (129669/250000)⟩, ⟨689, true, (19519/50000)⟩, ⟨678, true, (270457/1000000)⟩, ⟨568, true, (250709/500000)⟩, ⟨456, true, (73999/200000)⟩, ⟨367, true, (224221/1000000)⟩, ⟨356, true, (141503/500000)⟩, ⟨368, true, (96387/500000)⟩, ⟨15, true, (35379/250000)⟩, ⟨158, true, (488961/1000000)⟩, ⟨18, true, (196799/500000)⟩, ⟨58, true, (80381/100000)⟩, ⟨78, false, (268499/500000)⟩, ⟨48, true, (222469/500000)⟩, ⟨13, true, (41119/125000)⟩, ⟨178, true, (2341/10000)⟩, ⟨38, true, (90447/500000)⟩, ⟨47, true, (158163/1000000)⟩, ⟨69, true, (93939/500000)⟩, ⟨578, false, (31473/200000)⟩, ⟨378, true, (51037/200000)⟩, ⟨57, true, (246227/1000000)⟩, ⟨168, true, (37181/200000)⟩, ⟨36, true, (121259/1000000)⟩, ⟨157, true, (161861/1000000)⟩, ⟨67, true, (7113/62500)⟩, ⟨378, false, (68177/200000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 21, 22, 23, 26, 29, 31, 34, 36, 38, 40, 41, 42, 43, 45, 47, 55, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [17, 7, 47, 30, 13, 29, 14], ⟨156, true, (109337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [18, 8, 48, 31, 36, 25], ⟨568, false, (141507/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [35, 41, 27, 47, 21, 15, 17], ⟨17, true, (43819/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [36, 42, 28, 48, 24, 38], ⟨78, false, (133743/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [37, 43, 29, 49, 50, 18], ⟨157, true, (32733/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,6, false⟩, [38, 44, 30, 50, 16, 13], ⟨567, true, (69229/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 1, 47, 49, 55, 8, 7], ⟨67, true, (29289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [39, 2, 48, 50, 25, 23, 22], ⟨78, true, (119103/250000)⟩⟩]
def state87 : List Endpoint := [⟨78, true, (119103/250000)⟩, ⟨67, true, (29289/250000)⟩, ⟨567, true, (69229/500000)⟩, ⟨157, true, (32733/200000)⟩, ⟨78, false, (133743/250000)⟩, ⟨17, true, (43819/200000)⟩, ⟨568, false, (141507/250000)⟩, ⟨156, true, (109337/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,4, true⟩, [6, 15, 47, 2, 44, 57, 26], ⟨47, false, (28373/100000)⟩⟩, ⟨.polynomial 65, [37, 2, 19], ⟨37, true, (115659/250000)⟩⟩, ⟨.polynomial 66, [59, 57, 13], ⟨48, true, (90097/200000)⟩⟩, ⟨.polynomial 67, [37, 3, 50], ⟨58, true, (815639/1000000)⟩⟩, ⟨.polynomial 67, [47, 4, 51], ⟨57, false, (306813/1000000)⟩⟩, ⟨.polynomial 103, [14, 60, 40], ⟨18, true, (397917/1000000)⟩⟩, ⟨.polynomial 104, [7, 61, 21], ⟨78, true, (480613/1000000)⟩⟩, ⟨.polynomial 104, [11, 8, 62], ⟨678, false, (20301/62500)⟩⟩]
def state88 : List Endpoint := [⟨678, false, (20301/62500)⟩, ⟨78, true, (480613/1000000)⟩, ⟨18, true, (397917/1000000)⟩, ⟨57, false, (306813/1000000)⟩, ⟨58, true, (815639/1000000)⟩, ⟨48, true, (90097/200000)⟩, ⟨37, true, (115659/250000)⟩, ⟨47, false, (28373/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 95, [63, 39, 22], ⟨89, true, (335629/500000)⟩⟩, ⟨.polynomial 3, [60, 58, 12], ⟨145, true, (69933/200000)⟩⟩, ⟨.polynomial 74, [13, 57, 38], ⟨158, true, (98153/200000)⟩⟩, ⟨.polynomial 105, [13, 58, 26], ⟨568, true, (100383/200000)⟩⟩, ⟨.polynomial 75, [46, 67, 8, 13, 16], ⟨56, true, (13839/62500)⟩⟩, ⟨.polynomial 106, [18, 68, 7, 14, 17], ⟨16, true, (125229/1000000)⟩⟩, ⟨.polynomial 108, [15, 34, 69, 32, 6], ⟨36, true, (4179/31250)⟩⟩, ⟨.polynomial 109, [72, 3, 70, 32, 27], ⟨468, true, (287741/1000000)⟩⟩]
def state89 : List Endpoint := [⟨468, true, (287741/1000000)⟩, ⟨36, true, (4179/31250)⟩, ⟨16, true, (125229/1000000)⟩, ⟨56, true, (13839/62500)⟩, ⟨568, true, (100383/200000)⟩, ⟨158, true, (98153/200000)⟩, ⟨145, true, (69933/200000)⟩, ⟨89, true, (335629/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 119, [68, 4, 36, 23, 24], ⟨168, true, (51807/250000)⟩⟩, ⟨.polynomial 125, [15, 68, 47, 70, 12], ⟨347, true, (94087/500000)⟩⟩, ⟨.polynomial 137, [16, 67, 23, 0, 31], ⟨47, true, (81219/500000)⟩⟩, ⟨.polynomial 96, [17, 66, 12, 72, 58], ⟨57, true, (32167/125000)⟩⟩, ⟨.polynomial 96, [18, 67, 13, 73, 15], ⟨378, true, (142957/500000)⟩⟩, ⟨.polynomial 80, [11, 76, 10, 78, 71, 7, 33], ⟨148, true, (7967/25000)⟩⟩, ⟨.polynomial 138, [73, 77, 69, 79, 72, 23, 34], ⟨478, true, (20009/200000)⟩⟩, ⟨.polynomial 139, [6, 4, 7, 28, 1, 24, 27], ⟨146, true, (125277/500000)⟩⟩]
def state90 : List Endpoint := [⟨146, true, (125277/500000)⟩, ⟨478, true, (20009/200000)⟩, ⟨148, true, (7967/25000)⟩, ⟨378, true, (142957/500000)⟩, ⟨57, true, (32167/125000)⟩, ⟨47, true, (81219/500000)⟩, ⟨347, true, (94087/500000)⟩, ⟨168, true, (51807/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨146, true, (125277/500000)⟩, ⟨478, true, (20009/200000)⟩, ⟨148, true, (7967/25000)⟩, ⟨378, true, (142957/500000)⟩, ⟨57, true, (32167/125000)⟩, ⟨168, true, (51807/250000)⟩, ⟨36, true, (4179/31250)⟩, ⟨16, true, (125229/1000000)⟩, ⟨56, true, (13839/62500)⟩, ⟨89, true, (335629/500000)⟩, ⟨678, false, (20301/62500)⟩, ⟨78, true, (480613/1000000)⟩, ⟨18, true, (397917/1000000)⟩, ⟨58, true, (815639/1000000)⟩, ⟨48, true, (90097/200000)⟩, ⟨47, false, (28373/100000)⟩, ⟨67, true, (29289/250000)⟩, ⟨78, false, (133743/250000)⟩, ⟨17, true, (43819/200000)⟩, ⟨367, true, (224221/1000000)⟩, ⟨368, true, (96387/500000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 7, 9, 10, 11, 15, 16, 17, 18, 20, 21, 23, 25, 28, 29, 42, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 140, [19, 2, 3, 0, 20, 29, 10], ⟨134, true, (19829/40000)⟩⟩, ⟨.polynomial 100, [13, 29, 10, 30, 37, 2, 16], ⟨189, true, (191621/500000)⟩⟩, ⟨.polynomial 141, [14, 28, 0, 6, 38, 29, 24], ⟨157, true, (164657/1000000)⟩⟩, ⟨.polynomial 42, [33, 21, 16, 32, 17, 0, 27], ⟨178, true, (61741/250000)⟩⟩, ⟨.polynomial 115, [10, 20, 23], ⟨37, true, (95021/200000)⟩⟩, ⟨.polynomial 142, [0, 22, 8], ⟨38, true, (226047/1000000)⟩⟩, ⟨.polynomial 47, [10, 29, 33], ⟨78, false, (525889/1000000)⟩⟩, ⟨.polynomial 47, [11, 18, 34], ⟨58, true, (830949/1000000)⟩⟩]
def state91 : List Endpoint := [⟨58, true, (830949/1000000)⟩, ⟨78, false, (525889/1000000)⟩, ⟨38, true, (226047/1000000)⟩, ⟨37, true, (95021/200000)⟩, ⟨178, true, (61741/250000)⟩, ⟨157, true, (164657/1000000)⟩, ⟨189, true, (191621/500000)⟩, ⟨134, true, (19829/40000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 48, [15, 43, 13], ⟨18, true, (425457/1000000)⟩⟩, ⟨.polynomial 54, [42, 12, 36], ⟨358, true, (235957/500000)⟩⟩, ⟨.polynomial 57, [7, 37, 6], ⟨158, true, (504621/1000000)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (20171/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [37, 44, 19, 18, 4, 2, 1], ⟨568, true, (264737/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 45, 20, 19, 24, 16, 9], ⟨678, true, (287519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [37, 1, 49, 22, 37], ⟨56, false, (253751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [8, 1, 50, 31, 10, 9], ⟨36, true, (134377/1000000)⟩⟩]
def state92 : List Endpoint := [⟨36, true, (134377/1000000)⟩, ⟨56, false, (253751/1000000)⟩, ⟨678, true, (287519/1000000)⟩, ⟨568, true, (264737/500000)⟩, ⟨145, false, (20171/40000)⟩, ⟨158, true, (504621/1000000)⟩, ⟨358, true, (235957/500000)⟩, ⟨18, true, (425457/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨36, true, (134377/1000000)⟩, ⟨56, false, (253751/1000000)⟩, ⟨678, true, (287519/1000000)⟩, ⟨145, false, (20171/40000)⟩, ⟨158, true, (504621/1000000)⟩, ⟨18, true, (425457/1000000)⟩, ⟨58, true, (830949/1000000)⟩, ⟨78, false, (525889/1000000)⟩, ⟨378, true, (142957/500000)⟩, ⟨57, true, (32167/125000)⟩, ⟨67, true, (29289/250000)⟩, ⟨17, true, (43819/200000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 4, 5, 7, 8, 9, 19, 20, 32, 34, 37, 43, 45, 47, 49, 50, 51, 53] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [7, 2, 18, 10, 9, 6], ⟨56, true, (7207/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [8, 3, 19, 11, 12, 6], ⟨16, true, (133527/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,6, true⟩, [14, 15, 10, 18, 2, 3, 20], ⟨67, false, (62019/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [15, 16, 11, 19, 20, 7], ⟨157, true, (166429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [7, 0, 18, 19, 23, 3, 2], ⟨67, true, (25171/200000)⟩⟩]
def state93 : List Endpoint := [⟨67, true, (25171/200000)⟩, ⟨157, true, (166429/1000000)⟩, ⟨67, false, (62019/500000)⟩, ⟨16, true, (133527/1000000)⟩, ⟨56, true, (7207/31250)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (25171/200000)) (high := (62019/500000))
    hstate93 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmmp
