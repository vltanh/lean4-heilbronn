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

/-! The scalar contradiction of the AB/EF route Rmpmmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: tb15
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩]) ht15 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb22 := (Bracket.fact (0,4,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨148, false, (186840022759/250000000000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (437709/500000)⟩, ⟨134, false, (10895578907/12500000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70885572847/250000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (678791756163/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((678791756163/1000000000000))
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
    cap_seed hs (4,1,8) true (186840022759/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((186840022759/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (23385212831/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((23385212831/50000000000))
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
    cap_seed hs (3,4,1) true (10895578907/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((10895578907/12500000000))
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
    cap_seed hs (2,3,4) true (163465108711/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((163465108711/250000000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (13683493719/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13683493719/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (236198891991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-236198891991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(-1,[147, 489]), (-1,[148, 479]), (1,[149, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(-1,[578, 149]), (1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 2 4 1 8
def clause : Clause := [[(1,[124, 689]), (-1,[148, 269]), (-1,[128, 469]), (-1,[248, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,1,7,8,9⟩
def clause : Clause := [[(1,[157, 589]), (-1,[158, 579]), (-1,[159, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,7,8,9⟩
def clause : Clause := [[(1,[57, 589]), (-1,[58, 579]), (-1,[59, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (1,[789, 45]), (-1,[589, 47]), (-1,[579, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(1,[57, 789]), (-1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(1,[257, 489]), (-1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,2,4,1,8⟩
def clause : Clause := [[(1,[249, 189]), (-1,[129, 489]), (-1,[289, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(1,[57, 489]), (-1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.2
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 35, 32], ⟨157, false, (376129/1000000)⟩⟩, ⟨.polynomial 1, [2, 33, 30], ⟨179, false, (344423/1000000)⟩⟩, ⟨.polynomial 2, [62, 46, 60, 47, 8], ⟨234, true, (96621/1000000)⟩⟩, ⟨.polynomial 2, [63, 47, 61, 48, 19], ⟨138, true, (50981/500000)⟩⟩, ⟨.polynomial 3, [1, 38, 61, 48, 13], ⟨248, true, (47117/500000)⟩⟩, ⟨.polynomial 4, [61, 34, 60, 37, 6], ⟨247, true, (33043/250000)⟩⟩, ⟨.polynomial 5, [51, 40, 50, 43, 15], ⟨148, true, (263823/1000000)⟩⟩, ⟨.polynomial 6, [52, 36, 50, 39, 8], ⟨347, true, (12569/100000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (12569/100000)⟩, ⟨148, true, (263823/1000000)⟩, ⟨247, true, (33043/250000)⟩, ⟨248, true, (47117/500000)⟩, ⟨138, true, (50981/500000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨157, false, (376129/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [40, 36, 1, 37, 9], ⟨478, true, (47587/500000)⟩⟩, ⟨.polynomial 8, [51, 44, 50, 46, 18], ⟨157, true, (118819/1000000)⟩⟩, ⟨.polynomial 9, [52, 35, 51, 37, 9], ⟨359, true, (821/6250)⟩⟩, ⟨.polynomial 10, [83, 42, 75, 56, 16], ⟨14, true, (17183/100000)⟩⟩, ⟨.polynomial 11, [84, 39, 76, 54, 17], ⟨15, true, (24169/250000)⟩⟩, ⟨.polynomial 12, [73, 44, 62, 58, 26], ⟨139, true, (229143/1000000)⟩⟩, ⟨.polynomial 13, [68, 54, 65, 56, 29], ⟨156, true, (51159/500000)⟩⟩, ⟨.polynomial 14, [65, 46, 64, 8, 28], ⟨189, true, (173509/1000000)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (173509/1000000)⟩, ⟨156, true, (51159/500000)⟩, ⟨139, true, (229143/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨14, true, (17183/100000)⟩, ⟨359, true, (821/6250)⟩, ⟨157, true, (118819/1000000)⟩, ⟨478, true, (47587/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 41, 63, 43, 14], ⟨259, true, (50223/500000)⟩⟩, ⟨.polynomial 16, [68, 84, 65, 5, 66, 87, 39], ⟨169, true, (1537/15625)⟩⟩, ⟨.polynomial 17, [64, 83, 55, 89, 60, 88, 26], ⟨56, true, (106297/1000000)⟩⟩, ⟨.polynomial 18, [64, 67, 50, 78, 62, 70, 24], ⟨246, true, (67113/500000)⟩⟩, ⟨.polynomial 19, [51, 78, 6, 15, 63, 70, 28], ⟨289, true, (143843/1000000)⟩⟩, ⟨.polynomial 20, [91, 0, 83, 76, 89, 69, 42], ⟨468, true, (14743/125000)⟩⟩, ⟨.polynomial 21, [73, 65, 4, 19, 70, 67, 32], ⟨346, true, (133809/1000000)⟩⟩, ⟨.polynomial 22, [92, 12, 52, 96, 90, 64, 32], ⟨79, true, (18279/125000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (18279/125000)⟩, ⟨346, true, (133809/1000000)⟩, ⟨468, true, (14743/125000)⟩, ⟨289, true, (143843/1000000)⟩, ⟨246, true, (67113/500000)⟩, ⟨56, true, (106297/1000000)⟩, ⟨169, true, (1537/15625)⟩, ⟨259, true, (50223/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [56, 13, 53, 66, 55, 65, 33], ⟨179, true, (7029/50000)⟩⟩, ⟨.polynomial 24, [77, 56, 50, 81, 8, 57, 29], ⟨279, true, (28267/200000)⟩⟩, ⟨.polynomial 25, [67, 57, 51, 71, 15, 58, 30], ⟨379, true, (140333/1000000)⟩⟩, ⟨.polynomial 26, [53, 58, 51, 59, 52, 20, 31], ⟨789, true, (13149/125000)⟩⟩, ⟨.polynomial 27, [101, 60, 15, 20, 100, 63, 35], ⟨47, true, (18741/200000)⟩⟩, ⟨.polynomial 28, [26, 14, 74, 82, 89, 65, 42], ⟨356, true, (3679/25000)⟩⟩, ⟨.polynomial 29, [86, 56, 80, 65, 25, 20, 32], ⟨257, true, (27197/250000)⟩⟩, ⟨.polynomial 30, [24, 79, 81, 61, 26, 13, 44], ⟨689, true, (12791/100000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (12791/100000)⟩, ⟨257, true, (27197/250000)⟩, ⟨356, true, (3679/25000)⟩, ⟨47, true, (18741/200000)⟩, ⟨789, true, (13149/125000)⟩, ⟨379, true, (140333/1000000)⟩, ⟨279, true, (28267/200000)⟩, ⟨179, true, (7029/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [69, 71, 74, 23, 77, 58, 41], ⟨178, true, (48263/250000)⟩⟩, ⟨.polynomial 32, [69, 72, 3, 24, 10, 59, 42], ⟨678, true, (93331/1000000)⟩⟩, ⟨.polynomial 33, [31, 18, 90, 72, 94, 62, 42], ⟨289, true, (159199/1000000)⟩⟩, ⟨.polynomial 34, [106, 105, 12], ⟨34, true, (319809/1000000)⟩⟩, ⟨.polynomial 35, [106, 98, 14], ⟨48, true, (37993/125000)⟩⟩, ⟨.polynomial 36, [8, 13, 66], ⟨49, true, (332937/1000000)⟩⟩, ⟨.polynomial 37, [101, 100, 4], ⟨78, true, (279331/1000000)⟩⟩, ⟨.polynomial 38, [101, 100, 7], ⟨89, true, (31391/100000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (31391/100000)⟩, ⟨78, true, (279331/1000000)⟩, ⟨49, true, (332937/1000000)⟩, ⟨48, true, (37993/125000)⟩, ⟨34, true, (319809/1000000)⟩, ⟨289, true, (159199/1000000)⟩, ⟨678, true, (93331/1000000)⟩, ⟨178, true, (48263/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨89, true, (31391/100000)⟩, ⟨78, true, (279331/1000000)⟩, ⟨49, true, (332937/1000000)⟩, ⟨48, true, (37993/125000)⟩, ⟨34, true, (319809/1000000)⟩, ⟨289, true, (159199/1000000)⟩, ⟨178, true, (48263/250000)⟩, ⟨257, true, (27197/250000)⟩, ⟨789, true, (13149/125000)⟩, ⟨379, true, (140333/1000000)⟩, ⟨279, true, (28267/200000)⟩, ⟨179, true, (7029/50000)⟩, ⟨246, true, (67113/500000)⟩, ⟨56, true, (106297/1000000)⟩, ⟨169, true, (1537/15625)⟩, ⟨259, true, (50223/500000)⟩, ⟨15, true, (24169/250000)⟩, ⟨359, true, (821/6250)⟩, ⟨157, true, (118819/1000000)⟩, ⟨478, true, (47587/500000)⟩, ⟨347, true, (12569/100000)⟩, ⟨148, true, (263823/1000000)⟩, ⟨247, true, (33043/250000)⟩, ⟨138, true, (50981/500000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 14, 15, 20, 21, 22, 23, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 72, 73, 75, 78, 79, 80, 81, 82, 84, 85, 88, 90, 91, 96, 98, 100, 101, 102, 104, 105, 106, 110, 111, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [22, 7, 53], ⟨245, true, (8349/25000)⟩⟩, ⟨.polynomial 40, [23, 11, 51], ⟨249, true, (366507/1000000)⟩⟩, ⟨.polynomial 41, [65, 63, 16], ⟨129, true, (17773/62500)⟩⟩, ⟨.polynomial 42, [23, 60, 56], ⟨345, true, (31169/100000)⟩⟩, ⟨.polynomial 43, [24, 13, 54], ⟨349, true, (359023/1000000)⟩⟩, ⟨.polynomial 44, [58, 56, 23], ⟨145, true, (304819/1000000)⟩⟩, ⟨.polynomial 45, [57, 56, 17], ⟨149, true, (16329/50000)⟩⟩, ⟨.polynomial 46, [26, 57, 15], ⟨489, true, (146683/500000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (146683/500000)⟩, ⟨149, true, (16329/50000)⟩, ⟨145, true, (304819/1000000)⟩, ⟨349, true, (359023/1000000)⟩, ⟨345, true, (31169/100000)⟩, ⟨129, true, (17773/62500)⟩, ⟨249, true, (366507/1000000)⟩, ⟨245, true, (8349/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [11, 53], ⟨248, true, (98937/1000000)⟩⟩, ⟨.polynomial 48, [8, 37], ⟨258, true, (181277/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨134, false, (695181/1000000)⟩⟩, ⟨.polynomial 50, [7], ⟨135, false, (68831/100000)⟩⟩, ⟨.polynomial 51, [], ⟨348, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 25, 85, 89, 82, 10, 6], ⟨169, true, (6011/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [58, 75, 81, 90, 18, 38, 9], ⟨346, true, (11139/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [59, 76, 82, 91, 18, 6, 7], ⟨468, true, (83031/500000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (83031/500000)⟩, ⟨346, true, (11139/62500)⟩, ⟨169, true, (6011/40000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (68831/100000)⟩, ⟨134, false, (695181/1000000)⟩, ⟨258, true, (181277/1000000)⟩, ⟨248, true, (98937/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 1, 88, 89, 32, 74, 10], ⟨156, true, (39551/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 73, 87, 90, 18, 72, 23], ⟨678, true, (26719/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 64, 86, 88, 95, 84, 83], ⟨236, true, (116081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 72, 26, 41, 16, 12, 68], ⟨179, true, (7781/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [53, 6, 81, 83, 85, 43, 74], ⟨368, true, (1476/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [53, 74, 78, 41, 79, 15], ⟨157, true, (15387/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 0, 73, 75, 94, 35, 92], ⟨67, true, (95199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [52, 1, 74, 76, 14, 13, 85], ⟨278, true, (142349/1000000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (142349/1000000)⟩, ⟨67, true, (95199/1000000)⟩, ⟨157, true, (15387/125000)⟩, ⟨368, true, (1476/15625)⟩, ⟨179, true, (7781/50000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨678, true, (26719/200000)⟩, ⟨156, true, (39551/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [52, 72, 43, 77, 26, 95, 24], ⟨79, true, (46159/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [53, 73, 44, 78, 23, 40, 30], ⟨279, true, (165033/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [54, 74, 45, 79, 21, 43, 80], ⟨379, true, (76851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [54, 7, 77, 78, 68, 43, 98], ⟨57, false, (207393/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [55, 8, 78, 79, 92, 26], ⟨247, true, (29503/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [56, 9, 79, 80, 89, 24], ⟨347, true, (139721/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [57, 10, 80, 81, 51, 22], ⟨478, true, (97693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [58, 11, 81, 82, 60, 80], ⟨157, false, (69741/200000)⟩⟩]
def state8 : List Endpoint := [⟨157, false, (69741/200000)⟩, ⟨478, true, (97693/1000000)⟩, ⟨347, true, (139721/1000000)⟩, ⟨247, true, (29503/200000)⟩, ⟨57, false, (207393/500000)⟩, ⟨379, true, (76851/500000)⟩, ⟨279, true, (165033/1000000)⟩, ⟨79, true, (46159/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨157, false, (69741/200000)⟩, ⟨478, true, (97693/1000000)⟩, ⟨347, true, (139721/1000000)⟩, ⟨247, true, (29503/200000)⟩, ⟨57, false, (207393/500000)⟩, ⟨379, true, (76851/500000)⟩, ⟨279, true, (165033/1000000)⟩, ⟨79, true, (46159/250000)⟩, ⟨278, true, (142349/1000000)⟩, ⟨67, true, (95199/1000000)⟩, ⟨157, true, (15387/125000)⟩, ⟨368, true, (1476/15625)⟩, ⟨179, true, (7781/50000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨678, true, (26719/200000)⟩, ⟨156, true, (39551/250000)⟩, ⟨468, true, (83031/500000)⟩, ⟨169, true, (6011/40000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (68831/100000)⟩, ⟨134, false, (695181/1000000)⟩, ⟨257, true, (27197/250000)⟩, ⟨789, true, (13149/125000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 39, 40, 48, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [66, 62, 16], ⟨48, true, (176031/500000)⟩⟩, ⟨.polynomial 53, [10, 63, 15], ⟨78, true, (160897/500000)⟩⟩, ⟨.polynomial 54, [15, 61, 54], ⟨123, true, (302081/1000000)⟩⟩, ⟨.polynomial 55, [6, 24, 53], ⟨245, true, (349303/1000000)⟩⟩, ⟨.polynomial 56, [7, 10, 51], ⟨249, true, (101387/250000)⟩⟩, ⟨.polynomial 57, [64, 62, 22], ⟨129, true, (13451/40000)⟩⟩, ⟨.polynomial 58, [8, 59, 56], ⟨345, true, (325721/1000000)⟩⟩, ⟨.polynomial 59, [9, 12, 54], ⟨349, true, (386423/1000000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (386423/1000000)⟩, ⟨345, true, (325721/1000000)⟩, ⟨129, true, (13451/40000)⟩, ⟨249, true, (101387/250000)⟩, ⟨245, true, (349303/1000000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨78, true, (160897/500000)⟩, ⟨48, true, (176031/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [58, 56, 18], ⟨145, true, (38637/125000)⟩⟩, ⟨.polynomial 60, [59, 10, 54], ⟨458, true, (283693/1000000)⟩⟩, ⟨.polynomial 1, [58, 57, 22], ⟨149, true, (17081/50000)⟩⟩, ⟨.polynomial 61, [12, 58, 33], ⟨489, true, (59177/200000)⟩⟩, ⟨.polynomial 2, [9, 67, 73, 68, 42], ⟨234, true, (24933/250000)⟩⟩, ⟨.polynomial 2, [10, 68, 74, 69, 51], ⟨138, true, (21049/200000)⟩⟩, ⟨.polynomial 62, [7, 0, 69, 68, 34], ⟨358, true, (107943/1000000)⟩⟩, ⟨.polynomial 3, [2, 5, 11, 70, 46], ⟨248, true, (5413/50000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (5413/50000)⟩, ⟨358, true, (107943/1000000)⟩, ⟨138, true, (21049/200000)⟩, ⟨234, true, (24933/250000)⟩, ⟨489, true, (59177/200000)⟩, ⟨149, true, (17081/50000)⟩, ⟨458, true, (283693/1000000)⟩, ⟨145, true, (38637/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [76, 63, 11, 64, 42], ⟨247, true, (3859/25000)⟩⟩, ⟨.polynomial 5, [73, 7, 72, 8, 48], ⟨148, true, (272469/1000000)⟩⟩, ⟨.polynomial 6, [74, 65, 10, 66, 44], ⟨347, true, (5781/40000)⟩⟩, ⟨.polynomial 7, [67, 7, 1, 66, 45], ⟨478, true, (1993/20000)⟩⟩, ⟨.polynomial 8, [74, 70, 73, 11, 51], ⟨157, true, (24761/200000)⟩⟩, ⟨.polynomial 63, [75, 11, 6, 12, 52], ⟨158, true, (2809/10000)⟩⟩, ⟨.polynomial 9, [76, 66, 75, 68, 22], ⟨359, true, (141691/1000000)⟩⟩, ⟨.polynomial 64, [1, 67, 69, 68, 23], ⟨589, true, (99719/1000000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (99719/1000000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨158, true, (2809/10000)⟩, ⟨157, true, (24761/200000)⟩, ⟨478, true, (1993/20000)⟩, ⟨347, true, (5781/40000)⟩, ⟨148, true, (272469/1000000)⟩, ⟨247, true, (3859/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [21, 13, 18, 80, 59], ⟨139, true, (11477/40000)⟩⟩, ⟨.polynomial 15, [19, 69, 31, 71, 49], ⟨259, true, (135361/1000000)⟩⟩, ⟨.polynomial 17, [19, 90, 17, 93, 80, 92, 46], ⟨56, true, (35889/250000)⟩⟩, ⟨.polynomial 65, [16, 94, 2, 93, 19, 91, 47], ⟨69, true, (6789/50000)⟩⟩, ⟨.polynomial 18, [84, 85, 17, 41, 20, 87, 57], ⟨246, true, (42143/250000)⟩⟩, ⟨.polynomial 66, [20, 86, 75, 0, 78, 88, 55], ⟨256, true, (12507/125000)⟩⟩, ⟨.polynomial 19, [19, 91, 5, 14, 22, 88, 50], ⟨289, true, (61367/250000)⟩⟩, ⟨.polynomial 20, [97, 0, 93, 26, 30, 88, 72], ⟨468, true, (168567/1000000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (168567/1000000)⟩, ⟨289, true, (61367/250000)⟩, ⟨256, true, (12507/125000)⟩, ⟨246, true, (42143/250000)⟩, ⟨69, true, (6789/50000)⟩, ⟨56, true, (35889/250000)⟩, ⟨259, true, (135361/1000000)⟩, ⟨139, true, (11477/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [28, 18, 22, 29, 16, 86, 52], ⟨258, true, (30551/125000)⟩⟩, ⟨.polynomial 26, [78, 22, 9, 81, 77, 15, 61], ⟨789, true, (59047/500000)⟩⟩, ⟨.polynomial 27, [103, 82, 57, 15, 102, 84, 53], ⟨47, true, (121823/1000000)⟩⟩, ⟨.polynomial 68, [22, 14, 95, 88, 32, 85, 55], ⟨257, true, (3803/31250)⟩⟩, ⟨.polynomial 69, [96, 80, 25, 0, 30, 86, 70], ⟨157, true, (33687/250000)⟩⟩, ⟨.polynomial 70, [30, 80, 28, 48, 91, 5, 57], ⟨568, true, (23981/125000)⟩⟩, ⟨.polynomial 71, [27, 49, 13, 6, 30, 81, 58], ⟨689, true, (167689/1000000)⟩⟩, ⟨.polynomial 72, [26, 51, 99, 44, 36, 86, 59], ⟨279, true, (167723/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (167723/1000000)⟩, ⟨689, true, (167689/1000000)⟩, ⟨568, true, (23981/125000)⟩, ⟨157, true, (33687/250000)⟩, ⟨257, true, (3803/31250)⟩, ⟨47, true, (121823/1000000)⟩, ⟨789, true, (59047/500000)⟩, ⟨258, true, (30551/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [106, 102, 8], ⟨48, true, (354567/1000000)⟩⟩, ⟨.polynomial 36, [6, 48, 88], ⟨49, true, (399459/1000000)⟩⟩, ⟨.polynomial 73, [15, 104, 4], ⟨58, true, (107101/250000)⟩⟩, ⟨.polynomial 38, [105, 15, 4], ⟨89, true, (396469/1000000)⟩⟩, ⟨.polynomial 39, [27, 8, 94], ⟨245, true, (11533/31250)⟩⟩, ⟨.polynomial 40, [28, 5, 92], ⟨249, true, (415083/1000000)⟩⟩, ⟨.polynomial 74, [16, 105, 61], ⟨125, true, (17563/50000)⟩⟩, ⟨.polynomial 42, [28, 100, 97], ⟨345, true, (13221/40000)⟩⟩]
def state14 : List Endpoint := [⟨345, true, (13221/40000)⟩, ⟨125, true, (17563/50000)⟩, ⟨249, true, (415083/1000000)⟩, ⟨245, true, (11533/31250)⟩, ⟨89, true, (396469/1000000)⟩, ⟨58, true, (107101/250000)⟩, ⟨49, true, (399459/1000000)⟩, ⟨48, true, (354567/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨345, true, (13221/40000)⟩, ⟨125, true, (17563/50000)⟩, ⟨249, true, (415083/1000000)⟩, ⟨245, true, (11533/31250)⟩, ⟨89, true, (396469/1000000)⟩, ⟨58, true, (107101/250000)⟩, ⟨49, true, (399459/1000000)⟩, ⟨48, true, (354567/1000000)⟩, ⟨157, true, (33687/250000)⟩, ⟨257, true, (3803/31250)⟩, ⟨47, true, (121823/1000000)⟩, ⟨789, true, (59047/500000)⟩, ⟨258, true, (30551/125000)⟩, ⟨289, true, (61367/250000)⟩, ⟨256, true, (12507/125000)⟩, ⟨246, true, (42143/250000)⟩, ⟨69, true, (6789/50000)⟩, ⟨56, true, (35889/250000)⟩, ⟨259, true, (135361/1000000)⟩, ⟨139, true, (11477/40000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨478, true, (1993/20000)⟩, ⟨347, true, (5781/40000)⟩, ⟨148, true, (272469/1000000)⟩, ⟨247, true, (3859/25000)⟩, ⟨358, true, (107943/1000000)⟩, ⟨138, true, (21049/200000)⟩, ⟨149, true, (17081/50000)⟩, ⟨129, true, (13451/40000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨78, true, (160897/500000)⟩, ⟨57, false, (207393/500000)⟩, ⟨379, true, (76851/500000)⟩, ⟨278, true, (142349/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (695181/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 33, 34, 37, 42, 45, 46, 52, 53, 56, 66, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [35, 34, 23], ⟨138, false, (20991/31250)⟩⟩, ⟨.polynomial 43, [23, 33, 60], ⟨349, true, (391227/1000000)⟩⟩, ⟨.polynomial 44, [64, 62, 10], ⟨145, true, (80187/250000)⟩⟩, ⟨.polynomial 46, [24, 62, 14], ⟨489, true, (38843/125000)⟩⟩, ⟨.polynomial 47, [11, 58], ⟨248, true, (14427/125000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (169813/250000)⟩⟩, ⟨.polynomial 50, [6], ⟨135, false, (26779/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [61, 22, 85, 89, 43, 8, 4], ⟨156, true, (16119/100000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (16119/100000)⟩, ⟨135, false, (26779/40000)⟩, ⟨134, false, (169813/250000)⟩, ⟨248, true, (14427/125000)⟩, ⟨489, true, (38843/125000)⟩, ⟨145, true, (80187/250000)⟩, ⟨349, true, (391227/1000000)⟩, ⟨138, false, (20991/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [62, 23, 86, 90, 83, 36, 35], ⟨169, true, (79649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [62, 78, 25, 91, 16, 4, 5], ⟨468, true, (18843/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [63, 79, 26, 92, 40, 43, 21], ⟨678, true, (39569/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 66, 85, 87, 94, 40, 84], ⟨236, true, (23789/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 74, 21, 36, 40, 39, 70], ⟨179, true, (84819/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [58, 5, 84, 27, 86, 38, 39], ⟨368, true, (48073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 22, 74, 76, 92, 31, 90], ⟨67, true, (25341/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [55, 72, 36, 77, 21, 92, 19], ⟨79, true, (5357/25000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (5357/25000)⟩, ⟨67, true, (25341/250000)⟩, ⟨368, true, (48073/500000)⟩, ⟨179, true, (84819/500000)⟩, ⟨236, true, (23789/200000)⟩, ⟨678, true, (39569/250000)⟩, ⟨468, true, (18843/100000)⟩, ⟨169, true, (79649/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [56, 73, 37, 78, 19, 28], ⟨257, true, (121983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [57, 74, 38, 79, 19, 35, 30], ⟨279, true, (53219/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [58, 75, 39, 80, 16, 38, 81], ⟨379, true, (81337/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [58, 6, 78, 79, 91, 21], ⟨247, true, (2438/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [59, 7, 79, 80, 15, 90, 33], ⟨278, true, (166899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [60, 8, 80, 81, 89, 19], ⟨347, true, (145367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [61, 9, 81, 82, 45, 18], ⟨478, true, (20451/200000)⟩⟩, ⟨.polynomial 52, [101, 97, 13], ⟨48, true, (37443/100000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (37443/100000)⟩, ⟨478, true, (20451/200000)⟩, ⟨347, true, (145367/1000000)⟩, ⟨278, true, (166899/1000000)⟩, ⟨247, true, (2438/15625)⟩, ⟨379, true, (81337/500000)⟩, ⟨279, true, (53219/250000)⟩, ⟨257, true, (121983/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨48, true, (37443/100000)⟩, ⟨478, true, (20451/200000)⟩, ⟨347, true, (145367/1000000)⟩, ⟨278, true, (166899/1000000)⟩, ⟨247, true, (2438/15625)⟩, ⟨379, true, (81337/500000)⟩, ⟨279, true, (53219/250000)⟩, ⟨257, true, (121983/1000000)⟩, ⟨79, true, (5357/25000)⟩, ⟨67, true, (25341/250000)⟩, ⟨368, true, (48073/500000)⟩, ⟨179, true, (84819/500000)⟩, ⟨236, true, (23789/200000)⟩, ⟨678, true, (39569/250000)⟩, ⟨468, true, (18843/100000)⟩, ⟨169, true, (79649/500000)⟩, ⟨156, true, (16119/100000)⟩, ⟨135, false, (26779/40000)⟩, ⟨134, false, (169813/250000)⟩, ⟨248, true, (14427/125000)⟩, ⟨145, true, (80187/250000)⟩, ⟨138, false, (20991/31250)⟩, ⟨58, true, (107101/250000)⟩, ⟨157, true, (33687/250000)⟩, ⟨47, true, (121823/1000000)⟩, ⟨139, true, (11477/40000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨57, false, (207393/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 29, 32, 34, 43, 44, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 76, [24, 8, 52], ⟨49, true, (429103/1000000)⟩⟩, ⟨.polynomial 53, [10, 67, 14], ⟨78, true, (1102/3125)⟩⟩, ⟨.polynomial 54, [14, 65, 58], ⟨123, true, (60989/200000)⟩⟩, ⟨.polynomial 55, [7, 10, 58], ⟨245, true, (74203/200000)⟩⟩, ⟨.polynomial 56, [8, 10, 56], ⟨249, true, (115477/250000)⟩⟩, ⟨.polynomial 57, [68, 66, 20], ⟨129, true, (172649/500000)⟩⟩, ⟨.polynomial 58, [8, 63, 61], ⟨345, true, (331367/1000000)⟩⟩, ⟨.polynomial 59, [9, 12, 59], ⟨349, true, (401041/1000000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (401041/1000000)⟩, ⟨345, true, (331367/1000000)⟩, ⟨129, true, (172649/500000)⟩, ⟨249, true, (115477/250000)⟩, ⟨245, true, (74203/200000)⟩, ⟨123, true, (60989/200000)⟩, ⟨78, true, (1102/3125)⟩, ⟨49, true, (429103/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [63, 9, 58], ⟨458, true, (57651/200000)⟩⟩, ⟨.polynomial 1, [62, 61, 20], ⟨149, true, (177819/500000)⟩⟩, ⟨.polynomial 2, [7, 69, 75, 70, 31], ⟨234, true, (25711/250000)⟩⟩, ⟨.polynomial 2, [8, 70, 76, 71, 54], ⟨138, true, (26413/250000)⟩⟩, ⟨.polynomial 62, [5, 0, 71, 70, 30], ⟨358, true, (111547/1000000)⟩⟩, ⟨.polynomial 77, [72, 38, 5, 1, 31], ⟨389, true, (101663/1000000)⟩⟩, ⟨.polynomial 4, [78, 66, 9, 67, 46], ⟨247, true, (82121/500000)⟩⟩, ⟨.polynomial 5, [75, 6, 74, 35, 51], ⟨148, true, (277957/1000000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (277957/1000000)⟩, ⟨247, true, (82121/500000)⟩, ⟨389, true, (101663/1000000)⟩, ⟨358, true, (111547/1000000)⟩, ⟨138, true, (26413/250000)⟩, ⟨234, true, (25711/250000)⟩, ⟨149, true, (177819/500000)⟩, ⟨458, true, (57651/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [76, 68, 8, 69, 48], ⟨347, true, (9193/62500)⟩⟩, ⟨.polynomial 78, [39, 66, 86, 67, 44], ⟨589, true, (23381/200000)⟩⟩, ⟨.polynomial 12, [15, 8, 12, 78, 58], ⟨139, true, (29747/100000)⟩⟩, ⟨.polynomial 79, [43, 69, 17, 74, 46], ⟨478, true, (5319/50000)⟩⟩, ⟨.polynomial 15, [14, 69, 26, 71, 50], ⟨259, true, (37679/250000)⟩⟩, ⟨.polynomial 80, [71, 20, 3, 45, 70, 21, 66], ⟨789, true, (64471/500000)⟩⟩, ⟨.polynomial 17, [15, 90, 42, 93, 80, 92, 40], ⟨56, true, (149291/1000000)⟩⟩, ⟨.polynomial 65, [13, 94, 4, 93, 15, 91, 41], ⟨69, true, (144329/1000000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (144329/1000000)⟩, ⟨56, true, (149291/1000000)⟩, ⟨789, true, (64471/500000)⟩, ⟨259, true, (37679/250000)⟩, ⟨478, true, (5319/50000)⟩, ⟨139, true, (29747/100000)⟩, ⟨589, true, (23381/200000)⟩, ⟨347, true, (9193/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [84, 85, 14, 36, 16, 87, 59], ⟨246, true, (174377/1000000)⟩⟩, ⟨.polynomial 66, [45, 86, 76, 0, 79, 88, 57], ⟨256, true, (103117/1000000)⟩⟩, ⟨.polynomial 19, [16, 91, 7, 45, 18, 88, 44], ⟨289, true, (263963/1000000)⟩⟩, ⟨.polynomial 67, [23, 15, 18, 24, 46, 85, 45], ⟨258, true, (65397/250000)⟩⟩, ⟨.polynomial 27, [101, 81, 57, 11, 100, 83, 45], ⟨47, true, (6281/50000)⟩⟩, ⟨.polynomial 68, [18, 52, 93, 86, 26, 84, 47], ⟨257, true, (63583/500000)⟩⟩, ⟨.polynomial 69, [94, 79, 20, 0, 24, 85, 69], ⟨157, true, (1749/12500)⟩⟩, ⟨.polynomial 70, [24, 79, 51, 41, 89, 45, 49], ⟨568, true, (4247/20000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (4247/20000)⟩, ⟨157, true, (1749/12500)⟩, ⟨257, true, (63583/500000)⟩, ⟨47, true, (6281/50000)⟩, ⟨258, true, (65397/250000)⟩, ⟨289, true, (263963/1000000)⟩, ⟨256, true, (103117/1000000)⟩, ⟨246, true, (174377/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [22, 42, 13, 46, 24, 80, 50], ⟨689, true, (23471/125000)⟩⟩, ⟨.polynomial 36, [4, 41, 85], ⟨49, true, (4329/10000)⟩⟩, ⟨.polynomial 73, [11, 100, 2], ⟨58, true, (454641/1000000)⟩⟩, ⟨.polynomial 38, [101, 11, 2], ⟨89, true, (425097/1000000)⟩⟩, ⟨.polynomial 39, [21, 6, 91], ⟨245, true, (48051/125000)⟩⟩, ⟨.polynomial 40, [22, 43, 89], ⟨249, true, (235059/500000)⟩⟩, ⟨.polynomial 74, [12, 101, 54], ⟨125, true, (357307/1000000)⟩⟩, ⟨.polynomial 42, [22, 96, 94], ⟨345, true, (10409/31250)⟩⟩]
def state22 : List Endpoint := [⟨345, true, (10409/31250)⟩, ⟨125, true, (357307/1000000)⟩, ⟨249, true, (235059/500000)⟩, ⟨245, true, (48051/125000)⟩, ⟨89, true, (425097/1000000)⟩, ⟨58, true, (454641/1000000)⟩, ⟨49, true, (4329/10000)⟩, ⟨689, true, (23471/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨345, true, (10409/31250)⟩, ⟨125, true, (357307/1000000)⟩, ⟨249, true, (235059/500000)⟩, ⟨245, true, (48051/125000)⟩, ⟨89, true, (425097/1000000)⟩, ⟨58, true, (454641/1000000)⟩, ⟨49, true, (4329/10000)⟩, ⟨157, true, (1749/12500)⟩, ⟨257, true, (63583/500000)⟩, ⟨47, true, (6281/50000)⟩, ⟨258, true, (65397/250000)⟩, ⟨289, true, (263963/1000000)⟩, ⟨256, true, (103117/1000000)⟩, ⟨246, true, (174377/1000000)⟩, ⟨69, true, (144329/1000000)⟩, ⟨56, true, (149291/1000000)⟩, ⟨789, true, (64471/500000)⟩, ⟨259, true, (37679/250000)⟩, ⟨478, true, (5319/50000)⟩, ⟨139, true, (29747/100000)⟩, ⟨347, true, (9193/62500)⟩, ⟨148, true, (277957/1000000)⟩, ⟨247, true, (82121/500000)⟩, ⟨389, true, (101663/1000000)⟩, ⟨358, true, (111547/1000000)⟩, ⟨138, true, (26413/250000)⟩, ⟨149, true, (177819/500000)⟩, ⟨129, true, (172649/500000)⟩, ⟨123, true, (60989/200000)⟩, ⟨78, true, (1102/3125)⟩, ⟨48, true, (37443/100000)⟩, ⟨278, true, (166899/1000000)⟩, ⟨379, true, (81337/500000)⟩, ⟨134, false, (169813/250000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨57, false, (207393/500000)⟩, ⟨348, false, (249/1000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 34, 37, 38, 40, 43, 45, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 75, [33, 36, 21], ⟨138, false, (130059/200000)⟩⟩, ⟨.polynomial 43, [21, 33, 60], ⟨349, true, (201381/500000)⟩⟩, ⟨.polynomial 44, [64, 62, 9], ⟨145, true, (2037/6250)⟩⟩, ⟨.polynomial 81, [65, 21, 60], ⟨458, true, (14619/50000)⟩⟩, ⟨.polynomial 46, [22, 63, 20], ⟨489, true, (164161/500000)⟩⟩, ⟨.polynomial 47, [35, 59], ⟨248, true, (121881/1000000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (4213/6250)⟩⟩, ⟨.polynomial 50, [7], ⟨135, false, (20841/31250)⟩⟩]
def state23 : List Endpoint := [⟨135, false, (20841/31250)⟩, ⟨134, false, (4213/6250)⟩, ⟨248, true, (121881/1000000)⟩, ⟨489, true, (164161/500000)⟩, ⟨458, true, (14619/50000)⟩, ⟨145, true, (2037/6250)⟩, ⟨349, true, (201381/500000)⟩, ⟨138, false, (130059/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 21, 85, 89, 45, 9, 5], ⟨156, true, (81351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [63, 22, 86, 90, 83, 36, 35], ⟨169, true, (40601/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [63, 78, 24, 91, 40, 4, 5], ⟨468, true, (99507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [64, 79, 25, 92, 40, 42, 27], ⟨678, true, (176433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 67, 85, 87, 94, 40, 84], ⟨236, true, (1193/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 75, 21, 35, 40, 39, 71], ⟨179, true, (175409/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [59, 5, 84, 26, 86, 38, 39], ⟨368, true, (19329/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 22, 75, 77, 92, 30, 90], ⟨67, true, (12789/125000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (12789/125000)⟩, ⟨368, true, (19329/200000)⟩, ⟨179, true, (175409/1000000)⟩, ⟨236, true, (1193/10000)⟩, ⟨678, true, (176433/1000000)⟩, ⟨468, true, (99507/500000)⟩, ⟨169, true, (40601/250000)⟩, ⟨156, true, (81351/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [57, 73, 34, 78, 22, 92, 20], ⟨79, true, (113311/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [58, 74, 35, 79, 20, 27], ⟨257, true, (32113/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [59, 75, 36, 80, 20, 35, 29], ⟨279, true, (47349/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [60, 76, 37, 81, 17, 53, 42], ⟨379, true, (170639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [60, 6, 79, 80, 91, 22], ⟨247, true, (165681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 7, 80, 81, 15, 90, 32], ⟨278, true, (8717/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [62, 8, 81, 82, 89, 20], ⟨347, true, (147389/1000000)⟩⟩, ⟨.polynomial 52, [100, 96, 12], ⟨48, true, (192507/500000)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (192507/500000)⟩, ⟨347, true, (147389/1000000)⟩, ⟨278, true, (8717/50000)⟩, ⟨247, true, (165681/1000000)⟩, ⟨379, true, (170639/1000000)⟩, ⟨279, true, (47349/200000)⟩, ⟨257, true, (32113/250000)⟩, ⟨79, true, (113311/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨48, true, (192507/500000)⟩, ⟨347, true, (147389/1000000)⟩, ⟨278, true, (8717/50000)⟩, ⟨247, true, (165681/1000000)⟩, ⟨379, true, (170639/1000000)⟩, ⟨279, true, (47349/200000)⟩, ⟨257, true, (32113/250000)⟩, ⟨79, true, (113311/500000)⟩, ⟨67, true, (12789/125000)⟩, ⟨368, true, (19329/200000)⟩, ⟨179, true, (175409/1000000)⟩, ⟨236, true, (1193/10000)⟩, ⟨678, true, (176433/1000000)⟩, ⟨468, true, (99507/500000)⟩, ⟨169, true, (40601/250000)⟩, ⟨135, false, (20841/31250)⟩, ⟨134, false, (4213/6250)⟩, ⟨248, true, (121881/1000000)⟩, ⟨489, true, (164161/500000)⟩, ⟨458, true, (14619/50000)⟩, ⟨145, true, (2037/6250)⟩, ⟨138, false, (130059/200000)⟩, ⟨58, true, (454641/1000000)⟩, ⟨157, true, (1749/12500)⟩, ⟨47, true, (6281/50000)⟩, ⟨139, true, (29747/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨57, false, (207393/500000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 29, 31, 33, 43, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [24, 7, 49], ⟨49, true, (222621/500000)⟩⟩, ⟨.polynomial 53, [9, 64, 13], ⟨78, true, (74349/200000)⟩⟩, ⟨.polynomial 54, [13, 62, 55], ⟨123, true, (3053/10000)⟩⟩, ⟨.polynomial 55, [6, 9, 55], ⟨245, true, (387133/1000000)⟩⟩, ⟨.polynomial 56, [7, 9, 53], ⟨249, true, (247713/500000)⟩⟩, ⟨.polynomial 57, [65, 63, 19], ⟨129, true, (87101/250000)⟩⟩, ⟨.polynomial 58, [7, 60, 58], ⟨345, true, (333389/1000000)⟩⟩, ⟨.polynomial 59, [8, 11, 56], ⟨349, true, (102757/250000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (102757/250000)⟩, ⟨345, true, (333389/1000000)⟩, ⟨129, true, (87101/250000)⟩, ⟨249, true, (247713/500000)⟩, ⟨245, true, (387133/1000000)⟩, ⟨123, true, (3053/10000)⟩, ⟨78, true, (74349/200000)⟩, ⟨49, true, (222621/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [58, 57, 18], ⟨149, true, (361409/1000000)⟩⟩, ⟨.polynomial 2, [6, 65, 71, 66, 30], ⟨234, true, (53141/500000)⟩⟩, ⟨.polynomial 2, [7, 66, 72, 67, 50], ⟨138, true, (52851/500000)⟩⟩, ⟨.polynomial 77, [67, 36, 3, 0, 27], ⟨389, true, (105493/1000000)⟩⟩, ⟨.polynomial 4, [73, 61, 7, 62, 43], ⟨247, true, (170119/1000000)⟩⟩, ⟨.polynomial 6, [70, 62, 5, 63, 44], ⟨347, true, (148839/1000000)⟩⟩, ⟨.polynomial 78, [36, 60, 80, 61, 41], ⟨589, true, (122787/1000000)⟩⟩, ⟨.polynomial 12, [12, 6, 9, 72, 52], ⟨139, true, (301191/1000000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (301191/1000000)⟩, ⟨589, true, (122787/1000000)⟩, ⟨347, true, (148839/1000000)⟩, ⟨247, true, (170119/1000000)⟩, ⟨389, true, (105493/1000000)⟩, ⟨138, true, (52851/500000)⟩, ⟨234, true, (53141/500000)⟩, ⟨149, true, (361409/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 79, [40, 63, 14, 68, 43], ⟨478, true, (22303/200000)⟩⟩, ⟨.polynomial 82, [16, 65, 81, 68, 48], ⟨59, true, (94371/1000000)⟩⟩, ⟨.polynomial 15, [12, 64, 23, 66, 47], ⟨259, true, (79/500)⟩⟩, ⟨.polynomial 80, [66, 18, 4, 43, 65, 19, 61], ⟨789, true, (67129/500000)⟩⟩, ⟨.polynomial 17, [13, 85, 40, 88, 75, 87, 36], ⟨56, true, (151429/1000000)⟩⟩, ⟨.polynomial 65, [12, 89, 5, 88, 13, 86, 37], ⟨69, true, (148123/1000000)⟩⟩, ⟨.polynomial 18, [79, 80, 13, 33, 14, 82, 56], ⟨246, true, (22113/125000)⟩⟩, ⟨.polynomial 67, [19, 12, 42, 20, 40, 78, 39], ⟨258, true, (272373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨258, true, (272373/1000000)⟩, ⟨246, true, (22113/125000)⟩, ⟨69, true, (148123/1000000)⟩, ⟨56, true, (151429/1000000)⟩, ⟨789, true, (67129/500000)⟩, ⟨259, true, (79/500)⟩, ⟨59, true, (94371/1000000)⟩, ⟨478, true, (22303/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [41, 8, 42, 21, 19, 13, 40], ⟨289, true, (280847/1000000)⟩⟩, ⟨.polynomial 27, [95, 75, 53, 11, 94, 77, 40], ⟨47, true, (126357/1000000)⟩⟩, ⟨.polynomial 68, [16, 49, 87, 80, 23, 78, 42], ⟨257, true, (64847/500000)⟩⟩, ⟨.polynomial 69, [88, 73, 18, 0, 21, 79, 63], ⟨157, true, (2843/20000)⟩⟩, ⟨.polynomial 71, [19, 37, 12, 41, 20, 73, 44], ⟨689, true, (197447/1000000)⟩⟩, ⟨.polynomial 36, [3, 36, 78], ⟨49, true, (445979/1000000)⟩⟩, ⟨.polynomial 38, [93, 8, 1], ⟨89, true, (43857/100000)⟩⟩, ⟨.polynomial 39, [18, 4, 83], ⟨245, true, (392813/1000000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (392813/1000000)⟩, ⟨89, true, (43857/100000)⟩, ⟨49, true, (445979/1000000)⟩, ⟨689, true, (197447/1000000)⟩, ⟨157, true, (2843/20000)⟩, ⟨257, true, (64847/500000)⟩, ⟨47, true, (126357/1000000)⟩, ⟨289, true, (280847/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨245, true, (392813/1000000)⟩, ⟨89, true, (43857/100000)⟩, ⟨49, true, (445979/1000000)⟩, ⟨157, true, (2843/20000)⟩, ⟨257, true, (64847/500000)⟩, ⟨47, true, (126357/1000000)⟩, ⟨289, true, (280847/1000000)⟩, ⟨258, true, (272373/1000000)⟩, ⟨246, true, (22113/125000)⟩, ⟨69, true, (148123/1000000)⟩, ⟨56, true, (151429/1000000)⟩, ⟨789, true, (67129/500000)⟩, ⟨259, true, (79/500)⟩, ⟨59, true, (94371/1000000)⟩, ⟨478, true, (22303/200000)⟩, ⟨139, true, (301191/1000000)⟩, ⟨347, true, (148839/1000000)⟩, ⟨247, true, (170119/1000000)⟩, ⟨389, true, (105493/1000000)⟩, ⟨138, true, (52851/500000)⟩, ⟨149, true, (361409/1000000)⟩, ⟨129, true, (87101/250000)⟩, ⟨123, true, (3053/10000)⟩, ⟨78, true, (74349/200000)⟩, ⟨48, true, (192507/500000)⟩, ⟨278, true, (8717/50000)⟩, ⟨379, true, (170639/1000000)⟩, ⟨279, true, (47349/200000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 26, 29, 30, 32, 34, 36, 37, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [17, 27, 50], ⟨249, true, (62483/125000)⟩⟩, ⟨.polynomial 42, [17, 56, 54], ⟨345, true, (334839/1000000)⟩⟩, ⟨.polynomial 43, [18, 28, 52], ⟨349, true, (206239/500000)⟩⟩, ⟨.polynomial 44, [56, 54, 6], ⟨145, true, (6563/20000)⟩⟩, ⟨.polynomial 81, [57, 18, 52], ⟨458, true, (59503/200000)⟩⟩, ⟨.polynomial 46, [19, 55, 16], ⟨489, true, (338773/1000000)⟩⟩, ⟨.polynomial 47, [30, 51], ⟨248, true, (125327/1000000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (13437/20000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (13437/20000)⟩, ⟨248, true, (125327/1000000)⟩, ⟨489, true, (338773/1000000)⟩, ⟨458, true, (59503/200000)⟩, ⟨145, true, (6563/20000)⟩, ⟨349, true, (206239/500000)⟩, ⟨345, true, (334839/1000000)⟩, ⟨249, true, (62483/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [6], ⟨135, false, (665161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [54, 17, 76, 80, 74, 30, 29], ⟨169, true, (409/2500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [54, 69, 19, 81, 34, 3, 4], ⟨468, true, (204837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [55, 70, 20, 82, 34, 36, 22], ⟨678, true, (2889/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 58, 76, 78, 84, 34, 75], ⟨236, true, (7459/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [52, 66, 17, 30, 34, 33, 62], ⟨179, true, (88937/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 4, 73, 75, 77, 33, 32], ⟨368, true, (24279/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 18, 66, 68, 82, 25, 81], ⟨67, true, (51333/500000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (51333/500000)⟩, ⟨368, true, (24279/250000)⟩, ⟨179, true, (88937/500000)⟩, ⟨236, true, (7459/62500)⟩, ⟨678, true, (2889/15625)⟩, ⟨468, true, (204837/1000000)⟩, ⟨169, true, (409/2500)⟩, ⟨135, false, (665161/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [49, 64, 30, 69, 18, 29, 17], ⟨79, true, (232727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [50, 65, 31, 70, 17, 24], ⟨257, true, (132267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [51, 66, 32, 71, 17, 30, 24], ⟨279, true, (62601/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [52, 67, 33, 72, 16, 47, 37], ⟨379, true, (35033/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [52, 6, 70, 71, 63, 49, 33], ⟨57, false, (207273/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [53, 7, 71, 72, 83, 20], ⟨247, true, (170897/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [54, 8, 72, 73, 15, 82, 28], ⟨278, true, (89769/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 9, 73, 74, 81, 20], ⟨347, true, (149093/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (149093/1000000)⟩, ⟨278, true, (89769/500000)⟩, ⟨247, true, (170897/1000000)⟩, ⟨57, false, (207273/500000)⟩, ⟨379, true, (35033/200000)⟩, ⟨279, true, (62601/250000)⟩, ⟨257, true, (132267/1000000)⟩, ⟨79, true, (232727/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [91, 88, 13], ⟨48, true, (390837/1000000)⟩⟩, ⟨.polynomial 76, [30, 8, 75], ⟨49, true, (113021/250000)⟩⟩, ⟨.polynomial 53, [10, 90, 14], ⟨78, true, (190281/500000)⟩⟩, ⟨.polynomial 54, [14, 88, 81], ⟨123, true, (4771/15625)⟩⟩, ⟨.polynomial 55, [6, 10, 81], ⟨245, true, (99041/250000)⟩⟩, ⟨.polynomial 56, [7, 10, 79], ⟨249, true, (514301/1000000)⟩⟩, ⟨.polynomial 57, [91, 89, 20], ⟨129, true, (437/1250)⟩⟩, ⟨.polynomial 59, [7, 11, 81], ⟨349, true, (208629/500000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (208629/500000)⟩, ⟨129, true, (437/1250)⟩, ⟨249, true, (514301/1000000)⟩, ⟨245, true, (99041/250000)⟩, ⟨123, true, (4771/15625)⟩, ⟨78, true, (190281/500000)⟩, ⟨49, true, (113021/250000)⟩, ⟨48, true, (390837/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨349, true, (208629/500000)⟩, ⟨129, true, (437/1250)⟩, ⟨249, true, (514301/1000000)⟩, ⟨245, true, (99041/250000)⟩, ⟨123, true, (4771/15625)⟩, ⟨78, true, (190281/500000)⟩, ⟨49, true, (113021/250000)⟩, ⟨48, true, (390837/1000000)⟩, ⟨278, true, (89769/500000)⟩, ⟨57, false, (207273/500000)⟩, ⟨379, true, (35033/200000)⟩, ⟨279, true, (62601/250000)⟩, ⟨79, true, (232727/1000000)⟩, ⟨368, true, (24279/250000)⟩, ⟨179, true, (88937/500000)⟩, ⟨236, true, (7459/62500)⟩, ⟨468, true, (204837/1000000)⟩, ⟨135, false, (665161/1000000)⟩, ⟨134, false, (13437/20000)⟩, ⟨248, true, (125327/1000000)⟩, ⟨489, true, (338773/1000000)⟩, ⟨458, true, (59503/200000)⟩, ⟨47, true, (126357/1000000)⟩, ⟨139, true, (301191/1000000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 24, 25, 26, 27, 37, 47, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [46, 45, 14], ⟨149, true, (181937/500000)⟩⟩, ⟨.polynomial 2, [5, 53, 59, 54, 37], ⟨138, true, (105709/1000000)⟩⟩, ⟨.polynomial 77, [54, 25, 2, 0, 20], ⟨389, true, (107343/1000000)⟩⟩, ⟨.polynomial 4, [60, 48, 5, 49, 31], ⟨247, true, (43357/250000)⟩⟩, ⟨.polynomial 6, [57, 49, 4, 50, 32], ⟨347, true, (149931/1000000)⟩⟩, ⟨.polynomial 12, [9, 4, 6, 58, 38], ⟨139, true, (18917/62500)⟩⟩, ⟨.polynomial 79, [28, 49, 11, 54, 15], ⟨478, true, (113723/1000000)⟩⟩, ⟨.polynomial 84, [12, 49, 19, 50, 16], ⟨789, true, (68793/500000)⟩⟩]
def state34 : List Endpoint := [⟨789, true, (68793/500000)⟩, ⟨478, true, (113723/1000000)⟩, ⟨139, true, (18917/62500)⟩, ⟨347, true, (149931/1000000)⟩, ⟨247, true, (43357/250000)⟩, ⟨389, true, (107343/1000000)⟩, ⟨138, true, (105709/1000000)⟩, ⟨149, true, (181937/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 82, [14, 52, 68, 55, 36], ⟨59, true, (9557/100000)⟩⟩, ⟨.polynomial 15, [10, 51, 20, 53, 35], ⟨259, true, (162011/1000000)⟩⟩, ⟨.polynomial 65, [9, 73, 4, 72, 10, 71, 28], ⟨69, true, (18753/125000)⟩⟩, ⟨.polynomial 18, [64, 65, 10, 26, 11, 67, 41], ⟨246, true, (178193/1000000)⟩⟩, ⟨.polynomial 67, [15, 10, 33, 16, 31, 63, 30], ⟨258, true, (279303/1000000)⟩⟩, ⟨.polynomial 83, [32, 7, 33, 17, 15, 11, 31], ⟨289, true, (291347/1000000)⟩⟩, ⟨.polynomial 27, [79, 60, 39, 9, 78, 62, 31], ⟨47, true, (1982/15625)⟩⟩, ⟨.polynomial 85, [58, 17, 23, 62, 2, 60, 42], ⟨257, true, (8333/62500)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (8333/62500)⟩, ⟨47, true, (1982/15625)⟩, ⟨289, true, (291347/1000000)⟩, ⟨258, true, (279303/1000000)⟩, ⟨246, true, (178193/1000000)⟩, ⟨69, true, (18753/125000)⟩, ⟨259, true, (162011/1000000)⟩, ⟨59, true, (9557/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [73, 58, 15, 0, 17, 64, 48], ⟨157, true, (144169/1000000)⟩⟩, ⟨.polynomial 71, [16, 30, 11, 33, 17, 58, 35], ⟨689, true, (50659/250000)⟩⟩, ⟨.polynomial 36, [3, 30, 63], ⟨49, true, (18103/40000)⟩⟩, ⟨.polynomial 38, [78, 8, 1], ⟨89, true, (22283/50000)⟩⟩, ⟨.polynomial 39, [16, 4, 68], ⟨245, true, (99939/250000)⟩⟩, ⟨.polynomial 40, [17, 32, 66], ⟨249, true, (16151/31250)⟩⟩, ⟨.polynomial 42, [17, 72, 70], ⟨345, true, (335931/1000000)⟩⟩, ⟨.polynomial 43, [18, 33, 68], ⟨349, true, (26131/62500)⟩⟩]
def state36 : List Endpoint := [⟨349, true, (26131/62500)⟩, ⟨345, true, (335931/1000000)⟩, ⟨249, true, (16151/31250)⟩, ⟨245, true, (99939/250000)⟩, ⟨89, true, (22283/50000)⟩, ⟨49, true, (18103/40000)⟩, ⟨689, true, (50659/250000)⟩, ⟨157, true, (144169/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [72, 70, 7], ⟨145, true, (330169/1000000)⟩⟩, ⟨.polynomial 81, [73, 18, 68], ⟨458, true, (299723/1000000)⟩⟩, ⟨.polynomial 46, [19, 71, 18], ⟨489, true, (344309/1000000)⟩⟩, ⟨.polynomial 47, [34, 67], ⟨248, true, (63611/500000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (669831/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨135, false, (664069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [70, 18, 92, 96, 90, 31, 29], ⟨169, true, (82047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [70, 85, 20, 97, 38, 3, 4], ⟨468, true, (52001/250000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (52001/250000)⟩, ⟨169, true, (82047/500000)⟩, ⟨135, false, (664069/1000000)⟩, ⟨134, false, (669831/1000000)⟩, ⟨248, true, (63611/500000)⟩, ⟨489, true, (344309/1000000)⟩, ⟨458, true, (299723/1000000)⟩, ⟨145, true, (330169/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [71, 86, 21, 98, 37, 40, 24], ⟨678, true, (189791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 74, 92, 94, 100, 37, 91], ⟨236, true, (2387/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [68, 82, 18, 30, 35, 33, 78], ⟨179, true, (7197/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [66, 4, 89, 91, 90, 21], ⟨268, true, (3727/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 5, 90, 92, 94, 34, 33], ⟨368, true, (97419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [66, 80, 30, 85, 18, 28, 17], ⟨79, true, (236171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [67, 81, 31, 86, 17, 25], ⟨257, true, (67513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [68, 82, 32, 87, 17, 29, 25], ⟨279, true, (129141/500000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (129141/500000)⟩, ⟨257, true, (67513/500000)⟩, ⟨79, true, (236171/1000000)⟩, ⟨368, true, (97419/1000000)⟩, ⟨268, true, (3727/40000)⟩, ⟨179, true, (7197/40000)⟩, ⟨236, true, (2387/20000)⟩, ⟨678, true, (189791/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨279, true, (129141/500000)⟩, ⟨257, true, (67513/500000)⟩, ⟨79, true, (236171/1000000)⟩, ⟨368, true, (97419/1000000)⟩, ⟨268, true, (3727/40000)⟩, ⟨179, true, (7197/40000)⟩, ⟨236, true, (2387/20000)⟩, ⟨678, true, (189791/1000000)⟩, ⟨468, true, (52001/250000)⟩, ⟨169, true, (82047/500000)⟩, ⟨135, false, (664069/1000000)⟩, ⟨134, false, (669831/1000000)⟩, ⟨248, true, (63611/500000)⟩, ⟨489, true, (344309/1000000)⟩, ⟨458, true, (299723/1000000)⟩, ⟨349, true, (26131/62500)⟩, ⟨249, true, (16151/31250)⟩, ⟨47, true, (1982/15625)⟩, ⟨289, true, (291347/1000000)⟩, ⟨69, true, (18753/125000)⟩, ⟨59, true, (9557/100000)⟩, ⟨478, true, (113723/1000000)⟩, ⟨139, true, (18917/62500)⟩, ⟨389, true, (107343/1000000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 25, 26, 29, 31, 33, 34, 37, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [29, 43, 21, 48, 15, 24, 23], ⟨379, true, (88743/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [29, 6, 46, 47, 39, 26, 21], ⟨57, false, (82867/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [30, 7, 47, 48, 64, 63, 21], ⟨67, true, (51499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [31, 8, 48, 49, 60, 19], ⟨247, true, (10867/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [32, 9, 49, 50, 16, 59, 22], ⟨278, true, (182609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [33, 10, 50, 51, 58, 20], ⟨347, true, (75039/500000)⟩⟩, ⟨.polynomial 52, [68, 65, 14], ⟨48, true, (98501/250000)⟩⟩, ⟨.polynomial 76, [24, 9, 52], ⟨49, true, (456019/1000000)⟩⟩]
def state39 : List Endpoint := [⟨49, true, (456019/1000000)⟩, ⟨48, true, (98501/250000)⟩, ⟨347, true, (75039/500000)⟩, ⟨278, true, (182609/1000000)⟩, ⟨247, true, (10867/62500)⟩, ⟨67, true, (51499/500000)⟩, ⟨57, false, (82867/200000)⟩, ⟨379, true, (88743/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [5, 67, 15], ⟨78, true, (385789/1000000)⟩⟩, ⟨.polynomial 54, [15, 65, 58], ⟨123, true, (6107/20000)⟩⟩, ⟨.polynomial 55, [6, 11, 58], ⟨245, true, (200949/500000)⟩⟩, ⟨.polynomial 56, [7, 11, 56], ⟨249, true, (262577/500000)⟩⟩, ⟨.polynomial 86, [68, 16, 53], ⟨128, true, (11167/40000)⟩⟩, ⟨.polynomial 57, [69, 67, 22], ⟨129, true, (175047/500000)⟩⟩, ⟨.polynomial 59, [8, 13, 59], ⟨349, true, (105141/250000)⟩⟩, ⟨.polynomial 1, [61, 60, 20], ⟨149, true, (14637/40000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (14637/40000)⟩, ⟨349, true, (105141/250000)⟩, ⟨129, true, (175047/500000)⟩, ⟨128, true, (11167/40000)⟩, ⟨249, true, (262577/500000)⟩, ⟨245, true, (200949/500000)⟩, ⟨123, true, (6107/20000)⟩, ⟨78, true, (385789/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [72, 34, 3, 70, 47], ⟨268, true, (23301/250000)⟩⟩, ⟨.polynomial 2, [7, 69, 75, 70, 53], ⟨138, true, (10571/100000)⟩⟩, ⟨.polynomial 77, [70, 40, 3, 0, 29], ⟨389, true, (54197/500000)⟩⟩, ⟨.polynomial 4, [76, 64, 7, 65, 47], ⟨247, true, (175331/1000000)⟩⟩, ⟨.polynomial 6, [73, 65, 5, 66, 48], ⟨347, true, (150511/1000000)⟩⟩, ⟨.polynomial 12, [11, 5, 7, 74, 54], ⟨139, true, (303639/1000000)⟩⟩, ⟨.polynomial 79, [39, 65, 13, 70, 20], ⟨478, true, (14383/125000)⟩⟩, ⟨.polynomial 84, [14, 65, 25, 66, 21], ⟨789, true, (69801/500000)⟩⟩]
def state41 : List Endpoint := [⟨789, true, (69801/500000)⟩, ⟨478, true, (14383/125000)⟩, ⟨139, true, (303639/1000000)⟩, ⟨347, true, (150511/1000000)⟩, ⟨247, true, (175331/1000000)⟩, ⟨389, true, (54197/500000)⟩, ⟨138, true, (10571/100000)⟩, ⟨268, true, (23301/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [16, 68, 84, 71, 52], ⟨59, true, (4813/50000)⟩⟩, ⟨.polynomial 15, [11, 67, 25, 69, 51], ⟨259, true, (164271/1000000)⟩⟩, ⟨.polynomial 65, [10, 89, 4, 88, 11, 87, 37], ⟨69, true, (75677/500000)⟩⟩, ⟨.polynomial 18, [80, 81, 11, 33, 12, 83, 57], ⟨246, true, (44749/250000)⟩⟩, ⟨.polynomial 67, [17, 10, 42, 18, 40, 79, 39], ⟨258, true, (2833/10000)⟩⟩, ⟨.polynomial 83, [41, 7, 42, 19, 17, 11, 40], ⟨289, true, (59501/200000)⟩⟩, ⟨.polynomial 27, [95, 76, 55, 9, 94, 78, 40], ⟨47, true, (127141/1000000)⟩⟩, ⟨.polynomial 85, [74, 19, 26, 78, 2, 76, 58], ⟨257, true, (135783/1000000)⟩⟩]
def state42 : List Endpoint := [⟨257, true, (135783/1000000)⟩, ⟨47, true, (127141/1000000)⟩, ⟨289, true, (59501/200000)⟩, ⟨258, true, (2833/10000)⟩, ⟨246, true, (44749/250000)⟩, ⟨69, true, (75677/500000)⟩, ⟨259, true, (164271/1000000)⟩, ⟨59, true, (4813/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [89, 74, 16, 0, 18, 80, 64], ⟨157, true, (145571/1000000)⟩⟩, ⟨.polynomial 71, [17, 36, 11, 41, 18, 74, 44], ⟨689, true, (2059/10000)⟩⟩, ⟨.polynomial 36, [3, 36, 79], ⟨49, true, (57039/125000)⟩⟩, ⟨.polynomial 38, [94, 8, 1], ⟨89, true, (225127/500000)⟩⟩, ⟨.polynomial 39, [16, 4, 84], ⟨245, true, (202057/500000)⟩⟩, ⟨.polynomial 40, [17, 37, 82], ⟨249, true, (526613/1000000)⟩⟩, ⟨.polynomial 88, [94, 21, 79], ⟨128, true, (69801/250000)⟩⟩, ⟨.polynomial 42, [18, 89, 87], ⟨345, true, (336511/1000000)⟩⟩]
def state43 : List Endpoint := [⟨345, true, (336511/1000000)⟩, ⟨128, true, (69801/250000)⟩, ⟨249, true, (526613/1000000)⟩, ⟨245, true, (202057/500000)⟩, ⟨89, true, (225127/500000)⟩, ⟨49, true, (57039/125000)⟩, ⟨689, true, (2059/10000)⟩, ⟨157, true, (145571/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨345, true, (336511/1000000)⟩, ⟨128, true, (69801/250000)⟩, ⟨249, true, (526613/1000000)⟩, ⟨245, true, (202057/500000)⟩, ⟨89, true, (225127/500000)⟩, ⟨49, true, (57039/125000)⟩, ⟨157, true, (145571/1000000)⟩, ⟨257, true, (135783/1000000)⟩, ⟨47, true, (127141/1000000)⟩, ⟨289, true, (59501/200000)⟩, ⟨258, true, (2833/10000)⟩, ⟨246, true, (44749/250000)⟩, ⟨69, true, (75677/500000)⟩, ⟨259, true, (164271/1000000)⟩, ⟨59, true, (4813/50000)⟩, ⟨789, true, (69801/500000)⟩, ⟨478, true, (14383/125000)⟩, ⟨139, true, (303639/1000000)⟩, ⟨347, true, (150511/1000000)⟩, ⟨247, true, (175331/1000000)⟩, ⟨389, true, (54197/500000)⟩, ⟨138, true, (10571/100000)⟩, ⟨149, true, (14637/40000)⟩, ⟨129, true, (175047/500000)⟩, ⟨123, true, (6107/20000)⟩, ⟨78, true, (385789/1000000)⟩, ⟨48, true, (98501/250000)⟩, ⟨278, true, (182609/1000000)⟩, ⟨379, true, (88743/500000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 30, 31, 33, 35, 39, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [18, 28, 49], ⟨349, true, (420997/1000000)⟩⟩, ⟨.polynomial 44, [53, 51, 7], ⟨145, true, (331571/1000000)⟩⟩, ⟨.polynomial 81, [54, 18, 49], ⟨458, true, (37633/125000)⟩⟩, ⟨.polynomial 46, [19, 52, 18], ⟨489, true, (173833/500000)⟩⟩, ⟨.polynomial 47, [30, 48], ⟨248, true, (128253/1000000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (668429/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨135, false, (663489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [51, 18, 72, 76, 70, 30, 29], ⟨169, true, (164437/1000000)⟩⟩]
def state44 : List Endpoint := [⟨169, true, (164437/1000000)⟩, ⟨135, false, (663489/1000000)⟩, ⟨134, false, (668429/1000000)⟩, ⟨248, true, (128253/1000000)⟩, ⟨489, true, (173833/500000)⟩, ⟨458, true, (37633/125000)⟩, ⟨145, true, (331571/1000000)⟩, ⟨349, true, (420997/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [51, 66, 20, 77, 34, 3, 4], ⟨468, true, (26223/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [52, 67, 21, 78, 34, 36, 24], ⟨678, true, (6023/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 55, 72, 74, 80, 34, 71], ⟨236, true, (119351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [50, 63, 18, 30, 34, 33, 59], ⟨179, true, (181359/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [48, 4, 70, 71, 13, 21], ⟨268, true, (18843/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 5, 71, 72, 74, 34, 33], ⟨368, true, (97591/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [48, 61, 30, 66, 19, 28, 18], ⟨79, true, (238243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [49, 62, 31, 67, 18, 25], ⟨257, true, (136687/1000000)⟩⟩]
def state45 : List Endpoint := [⟨257, true, (136687/1000000)⟩, ⟨79, true, (238243/1000000)⟩, ⟨368, true, (97591/1000000)⟩, ⟨268, true, (18843/200000)⟩, ⟨179, true, (181359/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨678, true, (6023/31250)⟩, ⟨468, true, (26223/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [50, 63, 32, 68, 18, 29, 25], ⟨279, true, (262813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [51, 64, 33, 69, 16, 46, 37], ⟨379, true, (22343/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [51, 6, 67, 68, 60, 48, 32], ⟨57, false, (82843/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 7, 68, 69, 84, 83, 31], ⟨67, true, (103231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [53, 8, 69, 70, 80, 22], ⟨247, true, (175587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [54, 9, 70, 71, 16, 22, 30], ⟨278, true, (92197/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 10, 71, 72, 79, 21], ⟨347, true, (150587/1000000)⟩⟩, ⟨.polynomial 52, [88, 85, 14], ⟨48, true, (49473/125000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (49473/125000)⟩, ⟨347, true, (150587/1000000)⟩, ⟨278, true, (92197/500000)⟩, ⟨247, true, (175587/1000000)⟩, ⟨67, true, (103231/1000000)⟩, ⟨57, false, (82843/200000)⟩, ⟨379, true, (22343/125000)⟩, ⟨279, true, (262813/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 76, [32, 9, 73], ⟨49, true, (28649/62500)⟩⟩, ⟨.polynomial 53, [5, 87, 15], ⟨78, true, (388967/1000000)⟩⟩, ⟨.polynomial 54, [15, 85, 79], ⟨123, true, (305351/1000000)⟩⟩, ⟨.polynomial 55, [6, 11, 79], ⟨245, true, (202637/500000)⟩⟩, ⟨.polynomial 56, [7, 11, 77], ⟨249, true, (2657/5000)⟩⟩, ⟨.polynomial 86, [88, 16, 74], ⟨128, true, (56043/200000)⟩⟩, ⟨.polynomial 57, [89, 88, 22], ⟨129, true, (350437/1000000)⟩⟩, ⟨.polynomial 59, [8, 13, 80], ⟨349, true, (422331/1000000)⟩⟩]
def state47 : List Endpoint := [⟨349, true, (422331/1000000)⟩, ⟨129, true, (350437/1000000)⟩, ⟨128, true, (56043/200000)⟩, ⟨249, true, (2657/5000)⟩, ⟨245, true, (202637/500000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨78, true, (388967/1000000)⟩, ⟨49, true, (28649/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨349, true, (422331/1000000)⟩, ⟨129, true, (350437/1000000)⟩, ⟨128, true, (56043/200000)⟩, ⟨249, true, (2657/5000)⟩, ⟨245, true, (202637/500000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨78, true, (388967/1000000)⟩, ⟨49, true, (28649/62500)⟩, ⟨48, true, (49473/125000)⟩, ⟨278, true, (92197/500000)⟩, ⟨57, false, (82843/200000)⟩, ⟨379, true, (22343/125000)⟩, ⟨279, true, (262813/1000000)⟩, ⟨79, true, (238243/1000000)⟩, ⟨368, true, (97591/1000000)⟩, ⟨179, true, (181359/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨468, true, (26223/125000)⟩, ⟨135, false, (663489/1000000)⟩, ⟨134, false, (668429/1000000)⟩, ⟨248, true, (128253/1000000)⟩, ⟨489, true, (173833/500000)⟩, ⟨458, true, (37633/125000)⟩, ⟨47, true, (127141/1000000)⟩, ⟨289, true, (59501/200000)⟩, ⟨139, true, (303639/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 40, 41, 49, 53, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [47, 46, 15], ⟨149, true, (367359/1000000)⟩⟩, ⟨.polynomial 87, [57, 25, 3, 56, 35], ⟨268, true, (4719/50000)⟩⟩, ⟨.polynomial 77, [55, 27, 2, 28, 21], ⟨389, true, (27259/250000)⟩⟩, ⟨.polynomial 4, [60, 49, 6, 50, 34], ⟨247, true, (88213/500000)⟩⟩, ⟨.polynomial 6, [58, 50, 4, 51, 35], ⟨347, true, (150821/1000000)⟩⟩, ⟨.polynomial 12, [10, 4, 6, 59, 41], ⟨139, true, (304313/1000000)⟩⟩, ⟨.polynomial 79, [29, 50, 12, 55, 16], ⟨478, true, (115877/1000000)⟩⟩, ⟨.polynomial 84, [13, 50, 20, 51, 17], ⟨789, true, (140821/1000000)⟩⟩]
def state48 : List Endpoint := [⟨789, true, (140821/1000000)⟩, ⟨478, true, (115877/1000000)⟩, ⟨139, true, (304313/1000000)⟩, ⟨347, true, (150821/1000000)⟩, ⟨247, true, (88213/500000)⟩, ⟨389, true, (27259/250000)⟩, ⟨268, true, (4719/50000)⟩, ⟨149, true, (367359/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [15, 53, 68, 56, 39], ⟨59, true, (3867/40000)⟩⟩, ⟨.polynomial 15, [10, 52, 21, 54, 38], ⟨259, true, (165587/1000000)⟩⟩, ⟨.polynomial 65, [9, 73, 4, 72, 10, 71, 29], ⟨69, true, (152211/1000000)⟩⟩, ⟨.polynomial 18, [65, 66, 10, 27, 11, 67, 44], ⟨246, true, (179483/1000000)⟩⟩, ⟨.polynomial 67, [16, 38, 34, 17, 32, 64, 31], ⟨258, true, (285717/1000000)⟩⟩, ⟨.polynomial 83, [33, 7, 34, 18, 16, 39, 32], ⟨289, true, (4707/15625)⟩⟩, ⟨.polynomial 27, [79, 61, 42, 9, 78, 63, 32], ⟨47, true, (127297/1000000)⟩⟩, ⟨.polynomial 85, [59, 18, 24, 63, 2, 61, 45], ⟨257, true, (27443/200000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (27443/200000)⟩, ⟨47, true, (127297/1000000)⟩, ⟨289, true, (4707/15625)⟩, ⟨258, true, (285717/1000000)⟩, ⟨246, true, (179483/1000000)⟩, ⟨69, true, (152211/1000000)⟩, ⟨259, true, (165587/1000000)⟩, ⟨59, true, (3867/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [73, 59, 15, 0, 17, 65, 51], ⟨157, true, (73219/500000)⟩⟩, ⟨.polynomial 71, [16, 31, 11, 34, 17, 59, 36], ⟨689, true, (207901/1000000)⟩⟩, ⟨.polynomial 36, [3, 31, 64], ⟨49, true, (22927/50000)⟩⟩, ⟨.polynomial 38, [78, 8, 1], ⟨89, true, (56639/125000)⟩⟩, ⟨.polynomial 39, [16, 4, 69], ⟨245, true, (406641/1000000)⟩⟩, ⟨.polynomial 40, [17, 33, 67], ⟨249, true, (532239/1000000)⟩⟩, ⟨.polynomial 88, [78, 20, 64], ⟨128, true, (14019/50000)⟩⟩, ⟨.polynomial 42, [18, 74, 72], ⟨345, true, (336821/1000000)⟩⟩]
def state50 : List Endpoint := [⟨345, true, (336821/1000000)⟩, ⟨128, true, (14019/50000)⟩, ⟨249, true, (532239/1000000)⟩, ⟨245, true, (406641/1000000)⟩, ⟨89, true, (56639/125000)⟩, ⟨49, true, (22927/50000)⟩, ⟨689, true, (207901/1000000)⟩, ⟨157, true, (73219/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [19, 35, 70], ⟨349, true, (84513/200000)⟩⟩, ⟨.polynomial 44, [74, 72, 8], ⟨145, true, (166219/500000)⟩⟩, ⟨.polynomial 81, [75, 19, 70], ⟨458, true, (301877/1000000)⟩⟩, ⟨.polynomial 46, [20, 73, 19], ⟨489, true, (174849/500000)⟩⟩, ⟨.polynomial 47, [36, 69], ⟨248, true, (2013/15625)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (333781/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨135, false, (663179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [72, 19, 93, 97, 91, 32, 30], ⟨169, true, (41169/250000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (41169/250000)⟩, ⟨135, false, (663179/1000000)⟩, ⟨134, false, (333781/500000)⟩, ⟨248, true, (2013/15625)⟩, ⟨489, true, (174849/500000)⟩, ⟨458, true, (301877/1000000)⟩, ⟨145, true, (166219/500000)⟩, ⟨349, true, (84513/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [72, 87, 21, 98, 40, 3, 4], ⟨468, true, (210809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [73, 88, 22, 99, 39, 42, 25], ⟨678, true, (97253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [71, 83, 18, 30, 35, 33, 79], ⟨179, true, (182257/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [69, 3, 90, 91, 12, 21], ⟨268, true, (47509/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [70, 4, 91, 92, 94, 62, 33], ⟨368, true, (3053/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [69, 81, 30, 86, 18, 28, 17], ⟨79, true, (14969/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [70, 82, 31, 87, 17, 25], ⟨257, true, (13767/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [71, 83, 32, 88, 17, 29, 25], ⟨279, true, (66367/250000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (66367/250000)⟩, ⟨257, true, (13767/100000)⟩, ⟨79, true, (14969/62500)⟩, ⟨368, true, (3053/31250)⟩, ⟨268, true, (47509/500000)⟩, ⟨179, true, (182257/1000000)⟩, ⟨678, true, (97253/500000)⟩, ⟨468, true, (210809/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨279, true, (66367/250000)⟩, ⟨257, true, (13767/100000)⟩, ⟨79, true, (14969/62500)⟩, ⟨368, true, (3053/31250)⟩, ⟨268, true, (47509/500000)⟩, ⟨179, true, (182257/1000000)⟩, ⟨678, true, (97253/500000)⟩, ⟨468, true, (210809/1000000)⟩, ⟨169, true, (41169/250000)⟩, ⟨135, false, (663179/1000000)⟩, ⟨134, false, (333781/500000)⟩, ⟨248, true, (2013/15625)⟩, ⟨489, true, (174849/500000)⟩, ⟨458, true, (301877/1000000)⟩, ⟨349, true, (84513/200000)⟩, ⟨128, true, (14019/50000)⟩, ⟨249, true, (532239/1000000)⟩, ⟨47, true, (127297/1000000)⟩, ⟨289, true, (4707/15625)⟩, ⟨69, true, (152211/1000000)⟩, ⟨59, true, (3867/40000)⟩, ⟨478, true, (115877/1000000)⟩, ⟨139, true, (304313/1000000)⟩, ⟨389, true, (27259/250000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 25, 26, 29, 31, 33, 34, 37, 45, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [32, 44, 21, 49, 14, 27, 23], ⟨379, true, (179469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [32, 6, 47, 48, 40, 29, 21], ⟨57, false, (207071/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [33, 7, 48, 49, 64, 63, 21], ⟨67, true, (103381/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [34, 8, 49, 50, 60, 19], ⟨247, true, (176573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [35, 9, 50, 51, 15, 19, 22], ⟨278, true, (185633/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [36, 10, 51, 52, 59, 19], ⟨347, true, (75431/500000)⟩⟩, ⟨.polynomial 52, [68, 65, 13], ⟨48, true, (396809/1000000)⟩⟩, ⟨.polynomial 76, [24, 9, 53], ⟨49, true, (459801/1000000)⟩⟩]
def state53 : List Endpoint := [⟨49, true, (459801/1000000)⟩, ⟨48, true, (396809/1000000)⟩, ⟨347, true, (75431/500000)⟩, ⟨278, true, (185633/1000000)⟩, ⟨247, true, (176573/1000000)⟩, ⟨67, true, (103381/1000000)⟩, ⟨57, false, (207071/500000)⟩, ⟨379, true, (179469/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [5, 67, 14], ⟨78, true, (390887/1000000)⟩⟩, ⟨.polynomial 55, [5, 10, 58], ⟨245, true, (407243/1000000)⟩⟩, ⟨.polynomial 56, [6, 10, 56], ⟨249, true, (535041/1000000)⟩⟩, ⟨.polynomial 86, [67, 15, 53], ⟨128, true, (140509/500000)⟩⟩, ⟨.polynomial 57, [68, 67, 20], ⟨129, true, (87669/250000)⟩⟩, ⟨.polynomial 59, [7, 12, 59], ⟨349, true, (423331/1000000)⟩⟩, ⟨.polynomial 1, [61, 60, 19], ⟨149, true, (368257/1000000)⟩⟩, ⟨.polynomial 87, [71, 33, 3, 70, 49], ⟨268, true, (95123/1000000)⟩⟩]
def state54 : List Endpoint := [⟨268, true, (95123/1000000)⟩, ⟨149, true, (368257/1000000)⟩, ⟨349, true, (423331/1000000)⟩, ⟨129, true, (87669/250000)⟩, ⟨128, true, (140509/500000)⟩, ⟨249, true, (535041/1000000)⟩, ⟨245, true, (407243/1000000)⟩, ⟨78, true, (390887/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [69, 38, 2, 42, 26], ⟨389, true, (10943/100000)⟩⟩, ⟨.polynomial 4, [74, 63, 6, 64, 48], ⟨247, true, (22133/125000)⟩⟩, ⟨.polynomial 6, [72, 64, 4, 65, 49], ⟨347, true, (37749/250000)⟩⟩, ⟨.polynomial 12, [43, 4, 6, 73, 55], ⟨139, true, (76187/250000)⟩⟩, ⟨.polynomial 79, [37, 64, 11, 69, 18], ⟨478, true, (116363/1000000)⟩⟩, ⟨.polynomial 84, [12, 64, 23, 65, 19], ⟨789, true, (141561/1000000)⟩⟩, ⟨.polynomial 82, [14, 67, 82, 70, 53], ⟨59, true, (96923/1000000)⟩⟩, ⟨.polynomial 15, [10, 66, 23, 68, 52], ⟨259, true, (166369/1000000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (166369/1000000)⟩, ⟨59, true, (96923/1000000)⟩, ⟨789, true, (141561/1000000)⟩, ⟨478, true, (116363/1000000)⟩, ⟨139, true, (76187/250000)⟩, ⟨347, true, (37749/250000)⟩, ⟨247, true, (22133/125000)⟩, ⟨389, true, (10943/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [9, 87, 4, 86, 10, 85, 34], ⟨69, true, (152733/1000000)⟩⟩, ⟨.polynomial 18, [79, 80, 10, 50, 11, 81, 58], ⟨246, true, (179773/1000000)⟩⟩, ⟨.polynomial 67, [16, 52, 39, 50, 37, 78, 36], ⟨258, true, (17947/62500)⟩⟩, ⟨.polynomial 83, [38, 7, 39, 51, 16, 53, 37], ⟨289, true, (151747/500000)⟩⟩, ⟨.polynomial 27, [93, 75, 56, 9, 92, 77, 37], ⟨47, true, (63691/500000)⟩⟩, ⟨.polynomial 85, [73, 18, 24, 77, 2, 75, 59], ⟨257, true, (863/6250)⟩⟩, ⟨.polynomial 69, [87, 73, 15, 0, 17, 79, 65], ⟨157, true, (36743/250000)⟩⟩, ⟨.polynomial 71, [16, 34, 11, 38, 17, 73, 41], ⟨689, true, (41821/200000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (41821/200000)⟩, ⟨157, true, (36743/250000)⟩, ⟨257, true, (863/6250)⟩, ⟨47, true, (63691/500000)⟩, ⟨289, true, (151747/500000)⟩, ⟨258, true, (17947/62500)⟩, ⟨246, true, (179773/1000000)⟩, ⟨69, true, (152733/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [3, 34, 78], ⟨49, true, (229943/500000)⟩⟩, ⟨.polynomial 38, [92, 8, 1], ⟨89, true, (227419/500000)⟩⟩, ⟨.polynomial 39, [16, 4, 83], ⟨245, true, (25509/62500)⟩⟩, ⟨.polynomial 40, [17, 35, 81], ⟨249, true, (133883/250000)⟩⟩, ⟨.polynomial 88, [92, 20, 78], ⟨128, true, (281123/1000000)⟩⟩, ⟨.polynomial 42, [18, 88, 86], ⟨345, true, (84249/250000)⟩⟩, ⟨.polynomial 43, [19, 37, 84], ⟨349, true, (84693/200000)⟩⟩, ⟨.polynomial 44, [88, 86, 8], ⟨145, true, (83243/250000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (83243/250000)⟩, ⟨349, true, (84693/200000)⟩, ⟨345, true, (84249/250000)⟩, ⟨128, true, (281123/1000000)⟩, ⟨249, true, (133883/250000)⟩, ⟨245, true, (25509/62500)⟩, ⟨89, true, (227419/500000)⟩, ⟨49, true, (229943/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨145, true, (83243/250000)⟩, ⟨349, true, (84693/200000)⟩, ⟨345, true, (84249/250000)⟩, ⟨128, true, (281123/1000000)⟩, ⟨249, true, (133883/250000)⟩, ⟨245, true, (25509/62500)⟩, ⟨89, true, (227419/500000)⟩, ⟨49, true, (229943/500000)⟩, ⟨257, true, (863/6250)⟩, ⟨47, true, (63691/500000)⟩, ⟨289, true, (151747/500000)⟩, ⟨258, true, (17947/62500)⟩, ⟨246, true, (179773/1000000)⟩, ⟨69, true, (152733/1000000)⟩, ⟨259, true, (166369/1000000)⟩, ⟨59, true, (96923/1000000)⟩, ⟨789, true, (141561/1000000)⟩, ⟨478, true, (116363/1000000)⟩, ⟨139, true, (76187/250000)⟩, ⟨247, true, (22133/125000)⟩, ⟨389, true, (10943/100000)⟩, ⟨149, true, (368257/1000000)⟩, ⟨129, true, (87669/250000)⟩, ⟨78, true, (390887/1000000)⟩, ⟨48, true, (396809/1000000)⟩, ⟨278, true, (185633/1000000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 31, 33, 35, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 81, [51, 17, 46], ⟨458, true, (302363/1000000)⟩⟩, ⟨.polynomial 46, [18, 49, 17], ⟨489, true, (87731/250000)⟩⟩, ⟨.polynomial 47, [26, 45], ⟨248, true, (64583/500000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (166757/250000)⟩⟩, ⟨.polynomial 50, [6], ⟨135, false, (165751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [48, 17, 69, 73, 67, 27, 26], ⟨169, true, (16483/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [48, 63, 19, 74, 30, 3, 4], ⟨468, true, (21141/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [49, 64, 20, 75, 30, 32, 23], ⟨678, true, (195623/1000000)⟩⟩]
def state58 : List Endpoint := [⟨678, true, (195623/1000000)⟩, ⟨468, true, (21141/100000)⟩, ⟨169, true, (16483/100000)⟩, ⟨135, false, (165751/250000)⟩, ⟨134, false, (166757/250000)⟩, ⟨248, true, (64583/500000)⟩, ⟨489, true, (87731/250000)⟩, ⟨458, true, (302363/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 60, 66, 35, 13, 10, 8], ⟨456, true, (172099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [48, 60, 17, 28, 31, 30, 56], ⟨179, true, (182813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [46, 4, 67, 68, 13, 20], ⟨268, true, (95507/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [47, 5, 68, 69, 71, 39, 31], ⟨368, true, (611/6250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [46, 58, 29, 63, 19, 27, 18], ⟨79, true, (30033/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [47, 59, 30, 64, 18, 24], ⟨257, true, (27651/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [48, 60, 31, 65, 18, 28, 24], ⟨279, true, (267041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [49, 61, 32, 66, 16, 44, 35], ⟨379, true, (1799/10000)⟩⟩]
def state59 : List Endpoint := [⟨379, true, (1799/10000)⟩, ⟨279, true, (267041/1000000)⟩, ⟨257, true, (27651/200000)⟩, ⟨79, true, (30033/125000)⟩, ⟨368, true, (611/6250)⟩, ⟨268, true, (95507/1000000)⟩, ⟨179, true, (182813/1000000)⟩, ⟨456, true, (172099/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [49, 6, 64, 65, 57, 46, 31], ⟨57, false, (207049/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 7, 65, 66, 81, 80, 30], ⟨67, true, (103473/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [51, 8, 66, 67, 77, 22], ⟨247, true, (3543/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [52, 9, 67, 68, 16, 22, 29], ⟨278, true, (93187/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [53, 10, 68, 69, 76, 21], ⟨347, true, (151019/1000000)⟩⟩, ⟨.polynomial 52, [85, 82, 14], ⟨48, true, (39741/100000)⟩⟩, ⟨.polynomial 76, [31, 9, 70], ⟨49, true, (230323/500000)⟩⟩, ⟨.polynomial 53, [5, 84, 15], ⟨78, true, (12253/31250)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (12253/31250)⟩, ⟨49, true, (230323/500000)⟩, ⟨48, true, (39741/100000)⟩, ⟨347, true, (151019/1000000)⟩, ⟨278, true, (93187/500000)⟩, ⟨247, true, (3543/20000)⟩, ⟨67, true, (103473/1000000)⟩, ⟨57, false, (207049/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 55, [5, 10, 75], ⟨245, true, (81681/200000)⟩⟩, ⟨.polynomial 56, [6, 10, 73], ⟨249, true, (537191/1000000)⟩⟩, ⟨.polynomial 86, [84, 15, 70], ⟨128, true, (281507/1000000)⟩⟩, ⟨.polynomial 57, [85, 84, 21], ⟨129, true, (35083/100000)⟩⟩, ⟨.polynomial 58, [7, 81, 79], ⟨345, true, (337019/1000000)⟩⟩, ⟨.polynomial 59, [8, 13, 77], ⟨349, true, (423919/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 20], ⟨149, true, (368813/1000000)⟩⟩, ⟨.polynomial 87, [89, 41, 4, 88, 67], ⟨268, true, (95569/1000000)⟩⟩]
def state61 : List Endpoint := [⟨268, true, (95569/1000000)⟩, ⟨149, true, (368813/1000000)⟩, ⟨349, true, (423919/1000000)⟩, ⟨345, true, (337019/1000000)⟩, ⟨129, true, (35083/100000)⟩, ⟨128, true, (281507/1000000)⟩, ⟨249, true, (537191/1000000)⟩, ⟨245, true, (81681/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨268, true, (95569/1000000)⟩, ⟨149, true, (368813/1000000)⟩, ⟨349, true, (423919/1000000)⟩, ⟨345, true, (337019/1000000)⟩, ⟨129, true, (35083/100000)⟩, ⟨249, true, (537191/1000000)⟩, ⟨245, true, (81681/200000)⟩, ⟨78, true, (12253/31250)⟩, ⟨49, true, (230323/500000)⟩, ⟨48, true, (39741/100000)⟩, ⟨278, true, (93187/500000)⟩, ⟨57, false, (207049/500000)⟩, ⟨379, true, (1799/10000)⟩, ⟨279, true, (267041/1000000)⟩, ⟨79, true, (30033/125000)⟩, ⟨368, true, (611/6250)⟩, ⟨456, true, (172099/500000)⟩, ⟨468, true, (21141/100000)⟩, ⟨135, false, (165751/250000)⟩, ⟨134, false, (166757/250000)⟩, ⟨248, true, (64583/500000)⟩, ⟨489, true, (87731/250000)⟩, ⟨458, true, (302363/1000000)⟩, ⟨145, true, (83243/250000)⟩, ⟨47, true, (63691/500000)⟩, ⟨289, true, (151747/500000)⟩, ⟨139, true, (76187/250000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 15, 16, 17, 19, 20, 23, 25, 27, 28, 29, 30, 31, 32, 41, 42, 50, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 77, [54, 26, 2, 29, 19], ⟨389, true, (109671/1000000)⟩⟩, ⟨.polynomial 4, [59, 48, 6, 49, 35], ⟨247, true, (177441/1000000)⟩⟩, ⟨.polynomial 6, [57, 49, 4, 50, 36], ⟨347, true, (151099/1000000)⟩⟩, ⟨.polynomial 12, [30, 4, 7, 58, 41], ⟨139, true, (305019/1000000)⟩⟩, ⟨.polynomial 79, [28, 49, 11, 54, 15], ⟨478, true, (58333/500000)⟩⟩, ⟨.polynomial 84, [12, 49, 19, 50, 16], ⟨789, true, (71009/500000)⟩⟩, ⟨.polynomial 82, [14, 52, 67, 55, 40], ⟨59, true, (97071/1000000)⟩⟩, ⟨.polynomial 89, [11, 28, 32, 8, 44], ⟨189, true, (54137/200000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (54137/200000)⟩, ⟨59, true, (97071/1000000)⟩, ⟨789, true, (71009/500000)⟩, ⟨478, true, (58333/500000)⟩, ⟨139, true, (305019/1000000)⟩, ⟨347, true, (151099/1000000)⟩, ⟨247, true, (177441/1000000)⟩, ⟨389, true, (109671/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 15, [12, 52, 21, 54, 40], ⟨259, true, (33367/200000)⟩⟩, ⟨.polynomial 17, [12, 71, 32, 73, 62, 72, 28], ⟨56, true, (154519/1000000)⟩⟩, ⟨.polynomial 65, [11, 74, 6, 73, 12, 72, 29], ⟨69, true, (153053/1000000)⟩⟩, ⟨.polynomial 18, [66, 67, 12, 39, 13, 68, 47], ⟨246, true, (44987/250000)⟩⟩, ⟨.polynomial 67, [18, 41, 34, 39, 32, 65, 31], ⟨258, true, (36001/125000)⟩⟩, ⟨.polynomial 83, [33, 9, 34, 40, 18, 42, 32], ⟨289, true, (76211/250000)⟩⟩, ⟨.polynomial 90, [30, 43, 31, 67, 36, 65, 33], ⟨568, true, (235613/1000000)⟩⟩, ⟨.polynomial 27, [81, 63, 46, 12, 80, 65, 33], ⟨47, true, (127431/1000000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (127431/1000000)⟩, ⟨568, true, (235613/1000000)⟩, ⟨289, true, (76211/250000)⟩, ⟨258, true, (36001/125000)⟩, ⟨246, true, (44987/250000)⟩, ⟨69, true, (153053/1000000)⟩, ⟨56, true, (154519/1000000)⟩, ⟨259, true, (33367/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 85, [61, 21, 26, 65, 3, 63, 49], ⟨257, true, (138593/1000000)⟩⟩, ⟨.polynomial 69, [75, 61, 18, 0, 21, 67, 54], ⟨157, true, (29459/200000)⟩⟩, ⟨.polynomial 71, [19, 33, 14, 35, 20, 61, 37], ⟨689, true, (209831/1000000)⟩⟩, ⟨.polynomial 36, [3, 33, 66], ⟨49, true, (92139/200000)⟩⟩, ⟨.polynomial 73, [10, 80, 5], ⟨58, true, (120783/250000)⟩⟩, ⟨.polynomial 38, [81, 10, 2], ⟨89, true, (113971/250000)⟩⟩, ⟨.polynomial 39, [20, 5, 72], ⟨245, true, (204517/500000)⟩⟩, ⟨.polynomial 40, [21, 36, 70], ⟨249, true, (268741/500000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (268741/500000)⟩, ⟨245, true, (204517/500000)⟩, ⟨89, true, (113971/250000)⟩, ⟨58, true, (120783/250000)⟩, ⟨49, true, (92139/200000)⟩, ⟨689, true, (209831/1000000)⟩, ⟨157, true, (29459/200000)⟩, ⟨257, true, (138593/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 88, [81, 24, 67], ⟨128, true, (281569/1000000)⟩⟩, ⟨.polynomial 43, [22, 37, 72], ⟨349, true, (423999/1000000)⟩⟩, ⟨.polynomial 44, [76, 74, 8], ⟨145, true, (66659/200000)⟩⟩, ⟨.polynomial 81, [77, 22, 72], ⟨458, true, (151333/500000)⟩⟩, ⟨.polynomial 46, [23, 75, 22], ⟨489, true, (87921/250000)⟩⟩, ⟨.polynomial 47, [38, 71], ⟨248, true, (64681/500000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (133341/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [73, 19, 94, 98, 92, 35, 32], ⟨169, true, (6597/40000)⟩⟩]
def state65 : List Endpoint := [⟨169, true, (6597/40000)⟩, ⟨134, false, (133341/200000)⟩, ⟨248, true, (64681/500000)⟩, ⟨489, true, (87921/250000)⟩, ⟨458, true, (151333/500000)⟩, ⟨145, true, (66659/200000)⟩, ⟨349, true, (423999/1000000)⟩, ⟨128, true, (281569/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨169, true, (6597/40000)⟩, ⟨134, false, (133341/200000)⟩, ⟨248, true, (64681/500000)⟩, ⟨489, true, (87921/250000)⟩, ⟨458, true, (151333/500000)⟩, ⟨145, true, (66659/200000)⟩, ⟨349, true, (423999/1000000)⟩, ⟨128, true, (281569/1000000)⟩, ⟨249, true, (268741/500000)⟩, ⟨245, true, (204517/500000)⟩, ⟨89, true, (113971/250000)⟩, ⟨58, true, (120783/250000)⟩, ⟨49, true, (92139/200000)⟩, ⟨47, true, (127431/1000000)⟩, ⟨289, true, (76211/250000)⟩, ⟨258, true, (36001/125000)⟩, ⟨69, true, (153053/1000000)⟩, ⟨259, true, (33367/200000)⟩, ⟨189, true, (54137/200000)⟩, ⟨59, true, (97071/1000000)⟩, ⟨789, true, (71009/500000)⟩, ⟨478, true, (58333/500000)⟩, ⟨389, true, (109671/1000000)⟩, ⟨149, true, (368813/1000000)⟩, ⟨78, true, (12253/31250)⟩, ⟨48, true, (39741/100000)⟩, ⟨278, true, (93187/500000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨359, true, (141691/1000000)⟩, ⟨15, true, (24169/250000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨458, false, (23385212831/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 21, 23, 24, 25, 26, 27, 31, 33, 39, 41, 42, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [40, 53, 16, 62, 25, 2, 3], ⟨468, true, (26471/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [41, 54, 17, 63, 25, 27, 21], ⟨678, true, (196311/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [36, 44, 23, 49, 14, 21, 12], ⟨79, true, (120361/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [37, 45, 24, 50, 12, 18], ⟨257, true, (69301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [38, 46, 25, 51, 12, 21, 18], ⟨279, true, (267977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [39, 47, 26, 52, 11, 35, 27], ⟨379, true, (563/3125)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,9, true⟩, [40, 48, 27, 53, 29, 49, 24], ⟨179, true, (7327/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [40, 0, 51, 52, 46, 38, 26], ⟨57, false, (51759/125000)⟩⟩]
def state66 : List Endpoint := [⟨57, false, (51759/125000)⟩, ⟨179, true, (7327/40000)⟩, ⟨379, true, (563/3125)⟩, ⟨279, true, (267977/1000000)⟩, ⟨257, true, (69301/500000)⟩, ⟨79, true, (120361/500000)⟩, ⟨678, true, (196311/1000000)⟩, ⟨468, true, (26471/125000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 1, 52, 53, 67, 66, 24], ⟨67, true, (103529/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [42, 2, 53, 54, 64, 17], ⟨247, true, (44373/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [43, 3, 54, 55, 12, 17, 24], ⟨278, true, (2919/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [44, 4, 55, 56, 63, 17], ⟨347, true, (151113/1000000)⟩⟩, ⟨.polynomial 52, [71, 69, 11], ⟨48, true, (49721/125000)⟩⟩, ⟨.polynomial 76, [26, 10, 57], ⟨49, true, (461153/1000000)⟩⟩, ⟨.polynomial 53, [5, 71, 12], ⟨78, true, (9821/25000)⟩⟩, ⟨.polynomial 55, [5, 11, 62], ⟨245, true, (204547/500000)⟩⟩]
def state67 : List Endpoint := [⟨245, true, (204547/500000)⟩, ⟨78, true, (9821/25000)⟩, ⟨49, true, (461153/1000000)⟩, ⟨48, true, (49721/125000)⟩, ⟨347, true, (151113/1000000)⟩, ⟨278, true, (2919/15625)⟩, ⟨247, true, (44373/250000)⟩, ⟨67, true, (103529/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 56, [6, 11, 60], ⟨249, true, (538469/1000000)⟩⟩, ⟨.polynomial 57, [71, 70, 17], ⟨129, true, (14037/40000)⟩⟩, ⟨.polynomial 58, [6, 67, 65], ⟨345, true, (337113/1000000)⟩⟩, ⟨.polynomial 59, [7, 13, 63], ⟨349, true, (424273/1000000)⟩⟩, ⟨.polynomial 1, [65, 64, 13], ⟨149, true, (14767/40000)⟩⟩, ⟨.polynomial 4, [76, 65, 4, 66, 54], ⟨247, true, (35533/200000)⟩⟩, ⟨.polynomial 6, [74, 66, 2, 67, 55], ⟨347, true, (151161/1000000)⟩⟩, ⟨.polynomial 12, [50, 2, 5, 75, 60], ⟨139, true, (152597/500000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (152597/500000)⟩, ⟨347, true, (151161/1000000)⟩, ⟨247, true, (35533/200000)⟩, ⟨149, true, (14767/40000)⟩, ⟨349, true, (424273/1000000)⟩, ⟨345, true, (337113/1000000)⟩, ⟨129, true, (14037/40000)⟩, ⟨249, true, (538469/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨139, true, (152597/500000)⟩, ⟨347, true, (151161/1000000)⟩, ⟨247, true, (35533/200000)⟩, ⟨149, true, (14767/40000)⟩, ⟨349, true, (424273/1000000)⟩, ⟨345, true, (337113/1000000)⟩, ⟨129, true, (14037/40000)⟩, ⟨249, true, (538469/1000000)⟩, ⟨245, true, (204547/500000)⟩, ⟨78, true, (9821/25000)⟩, ⟨49, true, (461153/1000000)⟩, ⟨48, true, (49721/125000)⟩, ⟨278, true, (2919/15625)⟩, ⟨57, false, (51759/125000)⟩, ⟨179, true, (7327/40000)⟩, ⟨379, true, (563/3125)⟩, ⟨279, true, (267977/1000000)⟩, ⟨79, true, (120361/500000)⟩, ⟨134, false, (133341/200000)⟩, ⟨248, true, (64681/500000)⟩, ⟨458, true, (151333/500000)⟩, ⟨145, true, (66659/200000)⟩, ⟨58, true, (120783/250000)⟩, ⟨47, true, (127431/1000000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨138, true, (10571/100000)⟩, ⟨489, false, (678791756163/1000000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 21, 25, 26, 28, 29, 35, 37, 51, 52, 53, 56, 57, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 79, [23, 34, 9, 39, 13], ⟨478, true, (29213/250000)⟩⟩, ⟨.polynomial 84, [10, 34, 18, 35, 14], ⟨789, true, (142297/1000000)⟩⟩, ⟨.polynomial 17, [7, 51, 23, 53, 44, 52, 20], ⟨56, true, (38663/250000)⟩⟩, ⟨.polynomial 65, [6, 54, 3, 53, 7, 52, 21], ⟨69, true, (153251/1000000)⟩⟩, ⟨.polynomial 18, [48, 49, 7, 29, 8, 50, 33], ⟨246, true, (180059/1000000)⟩⟩, ⟨.polynomial 66, [26, 50, 40, 0, 43, 51, 33], ⟨256, true, (106313/1000000)⟩⟩, ⟨.polynomial 67, [14, 32, 26, 30, 25, 48, 24], ⟨258, true, (72131/250000)⟩⟩, ⟨.polynomial 91, [41, 17, 16, 45, 29, 43, 34], ⟨57, true, (183197/1000000)⟩⟩]
def state69 : List Endpoint := [⟨57, true, (183197/1000000)⟩, ⟨258, true, (72131/250000)⟩, ⟨256, true, (106313/1000000)⟩, ⟨246, true, (180059/1000000)⟩, ⟨69, true, (153251/1000000)⟩, ⟨56, true, (38663/250000)⟩, ⟨789, true, (142297/1000000)⟩, ⟨478, true, (29213/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 85, [42, 15, 20, 46, 1, 44, 35], ⟨257, true, (1389/10000)⟩⟩, ⟨.polynomial 69, [56, 42, 12, 0, 15, 48, 39], ⟨157, true, (147493/1000000)⟩⟩, ⟨.polynomial 92, [63, 60, 5], ⟨24, true, (366059/1000000)⟩⟩, ⟨.polynomial 93, [64, 8, 5], ⟨25, true, (70793/200000)⟩⟩, ⟨.polynomial 94, [65, 8, 57], ⟨29, true, (339251/1000000)⟩⟩, ⟨.polynomial 40, [15, 29, 49], ⟨249, true, (269321/500000)⟩⟩, ⟨.polynomial 42, [15, 55, 53], ⟨345, true, (337161/1000000)⟩⟩, ⟨.polynomial 43, [16, 30, 51], ⟨349, true, (424321/1000000)⟩⟩]
def state70 : List Endpoint := [⟨349, true, (424321/1000000)⟩, ⟨345, true, (337161/1000000)⟩, ⟨249, true, (269321/500000)⟩, ⟨29, true, (339251/1000000)⟩, ⟨25, true, (70793/200000)⟩, ⟨24, true, (366059/1000000)⟩, ⟨157, true, (147493/1000000)⟩, ⟨257, true, (1389/10000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨349, true, (424321/1000000)⟩, ⟨345, true, (337161/1000000)⟩, ⟨249, true, (269321/500000)⟩, ⟨29, true, (339251/1000000)⟩, ⟨25, true, (70793/200000)⟩, ⟨24, true, (366059/1000000)⟩, ⟨157, true, (147493/1000000)⟩, ⟨257, true, (1389/10000)⟩, ⟨57, true, (183197/1000000)⟩, ⟨69, true, (153251/1000000)⟩, ⟨789, true, (142297/1000000)⟩, ⟨478, true, (29213/250000)⟩, ⟨149, true, (14767/40000)⟩, ⟨129, true, (14037/40000)⟩, ⟨48, true, (49721/125000)⟩, ⟨179, true, (7327/40000)⟩, ⟨379, true, (563/3125)⟩, ⟨279, true, (267977/1000000)⟩, ⟨123, true, (305351/1000000)⟩, ⟨236, true, (119351/1000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 19, 22, 27, 30, 31, 32, 40, 41, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 61, 62, 64, 65, 68, 69, 70] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 44, [27, 26, 6], ⟨145, true, (333493/1000000)⟩⟩, ⟨.polynomial 81, [28, 12, 24], ⟨458, true, (75713/250000)⟩⟩, ⟨.polynomial 46, [13, 27, 12], ⟨489, true, (352149/1000000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (666507/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨135, false, (662839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [26, 36, 14, 41, 13, 12, 27], ⟨567, true, (30217/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [26, 34, 38, 25, 8, 6, 18], ⟨469, true, (200507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [27, 35, 39, 26, 24, 23, 22], ⟨679, true, (48289/250000)⟩⟩]
def state71 : List Endpoint := [⟨679, true, (48289/250000)⟩, ⟨469, true, (200507/500000)⟩, ⟨567, true, (30217/250000)⟩, ⟨135, false, (662839/1000000)⟩, ⟨134, false, (666507/1000000)⟩, ⟨489, true, (352149/1000000)⟩, ⟨458, true, (75713/250000)⟩, ⟨145, true, (333493/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-49721/125000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305351/1000000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-14037/40000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((662839/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((666507/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((662839/1000000),[])]
def factor8 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((174287/250000),[]), (1,[3, 10])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-352149/1000000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-14767/40000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-183197/1000000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-30217/250000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-48289/250000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-200507/500000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6]), (1,[1])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor30 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-366059/1000000),[])]
def factor35 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-70793/200000),[])]
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-339251/1000000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (49721/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((49721/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (305351/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305351/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (14037/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((14037/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨345, true, (337161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((337161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (666507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((666507/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (662839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((662839/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (75713/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((75713/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (352149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((352149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (14767/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((14767/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (183197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((183197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (30217/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((30217/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (48289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((48289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (200507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((200507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (366059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((366059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (70793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((70793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (339251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((339251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((85831/500000),(416893/1000000)), ((267289/1000000),(416893/1000000)), ((654477/1000000),(402567/500000)), ((521543/1000000),(637961/1000000)), ((507761/1000000),(637961/1000000)), ((543733/1000000),(49343/62500)), ((74369/500000),(414127/1000000)), ((8671/40000),(539917/1000000)), ((595453/1000000),(220/251)), ((301781/500000),(798173/1000000)), ((177459/200000),1), ((160711/1000000),(240193/1000000)), ((18473/62500),(439903/1000000)), ((177367/200000),1)]

def box0 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(131433/250000)), ((26589/50000),(437709/500000)), ((507761/1000000),(78631/100000)), ((212349/500000),(197473/250000)), ((265221/500000),(436607/500000)), ((31023/250000),(57883/125000)), ((8671/40000),(607747/1000000)), ((3013/8000),(220/251)), ((106151/200000),(220/251)), ((705237/1000000),1), ((4951/40000),(236249/500000)), ((98091/500000),(31657/55000)), ((356391/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(55451/100000)⟩, ⟨1,3,true,(507761/1000000)⟩, ⟨1,11,false,(236249/500000)⟩, ⟨2,1,false,(131433/250000)⟩, ⟨3,12,true,(98091/500000)⟩, ⟨4,10,true,(705237/1000000)⟩, ⟨5,4,false,(197473/250000)⟩, ⟨6,3,false,(78631/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(131433/250000)), ((26589/50000),(437709/500000)), ((507761/1000000),(78631/100000)), ((212349/500000),(637961/1000000)), ((265221/500000),(49343/62500)), ((31023/250000),(57883/125000)), ((8671/40000),(607747/1000000)), ((3013/8000),(220/251)), ((106151/200000),(220/251)), ((705237/1000000),1), ((4951/40000),(591/1600)), ((98091/500000),(439903/1000000)), ((177367/200000),1)]
def cutGroup1 : List Cut := [⟨7,4,false,(97357/125000)⟩, ⟨8,4,false,(637961/1000000)⟩, ⟨8,11,false,(591/1600)⟩, ⟨9,12,false,(281777/500000)⟩, ⟨10,5,false,(78973/100000)⟩, ⟨10,13,true,(177367/200000)⟩, ⟨11,5,false,(49343/62500)⟩, ⟨11,12,false,(439903/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4951/40000),(55451/100000)), ((31021/250000),(131433/250000)), ((26589/50000),(437709/500000)), ((507761/1000000),(78631/100000)), ((212349/500000),(637961/1000000)), ((265221/500000),(49343/62500)), ((74369/500000),(57883/125000)), ((8671/40000),(557267/1000000)), ((204479/500000),(220/251)), ((301781/500000),(85059/100000)), ((705237/1000000),1), ((4951/40000),(591/1600)), ((98091/500000),(439903/1000000)), ((177367/200000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(139699/1000000)⟩, ⟨13,7,false,(557267/1000000)⟩, ⟨14,9,false,(85059/100000)⟩, ⟨15,8,true,(377207/1000000)⟩, ⟨16,8,true,(191433/500000)⟩, ⟨17,8,true,(204479/500000)⟩, ⟨18,9,true,(301781/500000)⟩, ⟨19,6,true,(74369/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4951/40000),(55451/100000)), ((74369/500000),(131433/250000)), ((26589/50000),(859631/1000000)), ((507761/1000000),(78631/100000)), ((212349/500000),(637961/1000000)), ((265221/500000),(49343/62500)), ((74369/500000),(414127/1000000)), ((8671/40000),(539917/1000000)), ((595453/1000000),(220/251)), ((301781/500000),(798173/1000000)), ((705237/1000000),1), ((4951/40000),(591/1600)), ((98091/500000),(439903/1000000)), ((177367/200000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(414127/1000000)⟩, ⟨21,8,true,(533697/1000000)⟩, ⟨22,9,false,(798173/1000000)⟩, ⟨23,8,true,(595453/1000000)⟩, ⟨24,7,false,(539917/1000000)⟩, ⟨25,2,false,(859631/1000000)⟩, ⟨26,1,true,(139699/1000000)⟩, ⟨27,1,true,(74369/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26677/200000),(416893/1000000)), ((74369/500000),(416893/1000000)), ((592041/1000000),(211491/250000)), ((507761/1000000),(637961/1000000)), ((507761/1000000),(637961/1000000)), ((543733/1000000),(49343/62500)), ((74369/500000),(414127/1000000)), ((8671/40000),(539917/1000000)), ((595453/1000000),(220/251)), ((301781/500000),(798173/1000000)), ((705237/1000000),1), ((4951/40000),(591/1600)), ((98091/500000),(439903/1000000)), ((177367/200000),1)]
def cutGroup4 : List Cut := [⟨28,3,false,(637961/1000000)⟩, ⟨28,4,true,(507761/1000000)⟩, ⟨29,1,false,(416893/1000000)⟩, ⟨30,0,false,(416893/1000000)⟩, ⟨31,2,true,(592041/1000000)⟩, ⟨31,5,true,(543733/1000000)⟩, ⟨32,2,false,(211491/250000)⟩, ⟨33,0,true,(26677/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((85831/500000),(416893/1000000)), ((267289/1000000),(416893/1000000)), ((654477/1000000),(211491/250000)), ((521543/1000000),(637961/1000000)), ((507761/1000000),(637961/1000000)), ((543733/1000000),(49343/62500)), ((74369/500000),(414127/1000000)), ((8671/40000),(539917/1000000)), ((595453/1000000),(220/251)), ((301781/500000),(798173/1000000)), ((705237/1000000),1), ((160711/1000000),(240193/1000000)), ((18473/62500),(439903/1000000)), ((177367/200000),1)]
def cutGroup5 : List Cut := [⟨34,0,true,(85831/500000)⟩, ⟨35,1,true,(150921/1000000)⟩, ⟨36,1,true,(267289/1000000)⟩, ⟨1,3,true,(521543/1000000)⟩, ⟨1,11,false,(240193/1000000)⟩, ⟨37,2,true,(654477/1000000)⟩, ⟨37,11,true,(160711/1000000)⟩, ⟨3,12,true,(18473/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨4,2,false,(402567/500000)⟩, ⟨4,10,true,(177459/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact coordinate_false p hbox hs hstate71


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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmmm
