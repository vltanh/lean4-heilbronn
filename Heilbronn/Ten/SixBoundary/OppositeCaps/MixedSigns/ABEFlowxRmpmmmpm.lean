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

/-! The scalar contradiction of the AB/EF route Rmpmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmpm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) true) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb23 := (Bracket.fact (9,2,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375667/500000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (32670484567/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,9) false (1565492299277/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1565492299277/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (375667/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((375667/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,8,9) true (35049/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((35049/40000))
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
    cap_seed hs (0,3,9) true (184427270851/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((184427270851/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,2,3) true (208325759183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((208325759183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109568624613/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109568624613/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (297191996571/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-297191996571/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,5) true (62291/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62291/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (14838813009/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-14838813009/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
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
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (-1,[127, 349]), (1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 0 4 1 6
def clause : Clause := [[(-1,[14, 369]), (1,[146, 39]), (-1,[16, 349]), (-1,[46, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 9 0 3 6 7
def clause : Clause := [[(-1,[36, 179]), (-1,[367, 19]), (-1,[67, 139]), (1,[37, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def terms : SignedPoly := earSupportTerms (3,0,1,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨9,0,5,6,7⟩
def clause : Clause := [[(-1,[59, 679]), (-1,[69, 579]), (1,[79, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 5 6 0 7 8 9
def clause : Clause := [[(-1,[78, 569]), (-1,[789, 56]), (-1,[89, 567]), (1,[79, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.supportPent (0,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C104.terms (by
      have h := p.upper_area.1
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C105.terms (by
      have h := p.upper_area.2
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 0 1 7 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 82, 50], ⟨69, false, (183703/500000)⟩⟩, ⟨.polynomial 1, [79, 76, 46], ⟨34, true, (316681/1000000)⟩⟩, ⟨.polynomial 2, [3, 31, 28], ⟨179, false, (344423/1000000)⟩⟩, ⟨.polynomial 3, [83, 70, 82, 73, 17], ⟨15, true, (53971/500000)⟩⟩, ⟨.polynomial 4, [79, 67, 76, 69, 16], ⟨69, true, (121219/1000000)⟩⟩, ⟨.polynomial 5, [90, 46, 85, 64, 13], ⟨38, true, (48707/500000)⟩⟩, ⟨.polynomial 6, [0, 49, 82, 50, 23], ⟨389, true, (103013/1000000)⟩⟩, ⟨.polynomial 7, [87, 41, 84, 47, 21], ⟨357, true, (53971/500000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (53971/500000)⟩, ⟨389, true, (103013/1000000)⟩, ⟨38, true, (48707/500000)⟩, ⟨69, true, (121219/1000000)⟩, ⟨15, true, (53971/500000)⟩, ⟨179, false, (344423/1000000)⟩, ⟨34, true, (316681/1000000)⟩, ⟨69, false, (183703/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 52, 67, 54, 17], ⟨138, true, (50981/500000)⟩⟩, ⟨.polynomial 9, [55, 35, 52, 38, 10], ⟨347, true, (114669/1000000)⟩⟩, ⟨.polynomial 10, [93, 2, 90, 65, 18], ⟨57, true, (62993/500000)⟩⟩, ⟨.polynomial 11, [91, 41, 81, 58, 24], ⟨359, true, (11033/100000)⟩⟩, ⟨.polynomial 12, [83, 42, 82, 43, 25], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 13, [92, 41, 80, 59, 16], ⟨14, true, (17183/100000)⟩⟩, ⟨.polynomial 14, [71, 53, 68, 60, 21], ⟨146, true, (129379/1000000)⟩⟩, ⟨.polynomial 15, [90, 36, 80, 42, 14], ⟨468, true, (35311/250000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (35311/250000)⟩, ⟨146, true, (129379/1000000)⟩, ⟨14, true, (17183/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (11033/100000)⟩, ⟨57, true, (62993/500000)⟩, ⟨347, true, (114669/1000000)⟩, ⟨138, true, (50981/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 47, 87, 60, 28], ⟨358, true, (24649/250000)⟩⟩, ⟨.polynomial 17, [93, 45, 84, 60, 20], ⟨49, true, (309749/1000000)⟩⟩, ⟨.polynomial 18, [94, 43, 85, 6, 21], ⟨59, true, (108409/1000000)⟩⟩, ⟨.polynomial 19, [71, 42, 68, 44, 16], ⟨259, true, (50223/500000)⟩⟩, ⟨.polynomial 20, [82, 94, 12, 104, 75, 18, 33], ⟨237, true, (123933/1000000)⟩⟩, ⟨.polynomial 21, [75, 3, 71, 7, 73, 96, 40], ⟨169, true, (6407/62500)⟩⟩, ⟨.polynomial 22, [68, 11, 51, 102, 12, 18, 35], ⟨137, true, (191427/1000000)⟩⟩, ⟨.polynomial 23, [62, 86, 60, 90, 14, 18, 37], ⟨168, true, (102051/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (102051/1000000)⟩, ⟨137, true, (191427/1000000)⟩, ⟨169, true, (6407/62500)⟩, ⟨237, true, (123933/1000000)⟩, ⟨259, true, (50223/500000)⟩, ⟨59, true, (108409/1000000)⟩, ⟨49, true, (309749/1000000)⟩, ⟨358, true, (24649/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 4, 58, 107, 100, 79, 32], ⟨79, true, (157737/1000000)⟩⟩, ⟨.polynomial 25, [105, 75, 13, 107, 6, 85, 39], ⟨256, true, (101257/1000000)⟩⟩, ⟨.polynomial 26, [72, 76, 54, 86, 69, 80, 29], ⟨246, true, (125753/1000000)⟩⟩, ⟨.polynomial 27, [15, 108, 8, 6, 103, 82, 43], ⟨279, true, (124237/1000000)⟩⟩, ⟨.polynomial 28, [26, 78, 103, 86, 106, 84, 46], ⟨346, true, (14699/100000)⟩⟩, ⟨.polynomial 29, [95, 77, 93, 79, 94, 1, 47], ⟨678, true, (2293/20000)⟩⟩, ⟨.polynomial 30, [113, 64, 85, 106, 111, 18, 36], ⟨57, true, (161407/1000000)⟩⟩, ⟨.polynomial 31, [0, 24, 95, 19, 102, 65, 45], ⟨578, true, (16693/125000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (16693/125000)⟩, ⟨57, true, (161407/1000000)⟩, ⟨678, true, (2293/20000)⟩, ⟨346, true, (14699/100000)⟩, ⟨279, true, (124237/1000000)⟩, ⟨246, true, (125753/1000000)⟩, ⟨256, true, (101257/1000000)⟩, ⟨79, true, (157737/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [89, 66, 61, 90, 85, 75, 35], ⟨247, true, (189/1000)⟩⟩, ⟨.polynomial 33, [67, 90, 5, 79, 91, 62, 34], ⟨237, true, (58683/250000)⟩⟩, ⟨.polynomial 34, [89, 62, 57, 91, 14, 63, 36], ⟨279, true, (28267/200000)⟩⟩, ⟨.polynomial 35, [58, 81, 69, 68, 23, 64, 36], ⟨357, true, (72517/500000)⟩⟩, ⟨.polynomial 36, [58, 82, 70, 21, 72, 65, 37], ⟨367, true, (74187/500000)⟩⟩, ⟨.polynomial 37, [116, 63, 104, 27, 113, 66, 40], ⟨47, true, (73299/500000)⟩⟩, ⟨.polynomial 38, [99, 61, 76, 93, 90, 2, 44], ⟨157, true, (61463/500000)⟩⟩, ⟨.polynomial 39, [70, 107, 110, 68, 112, 0, 52], ⟨178, true, (77889/500000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (77889/500000)⟩, ⟨157, true, (61463/500000)⟩, ⟨47, true, (73299/500000)⟩, ⟨367, true, (74187/500000)⟩, ⟨357, true, (72517/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨237, true, (58683/250000)⟩, ⟨247, true, (189/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨178, true, (77889/500000)⟩, ⟨157, true, (61463/500000)⟩, ⟨47, true, (73299/500000)⟩, ⟨367, true, (74187/500000)⟩, ⟨357, true, (72517/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨237, true, (58683/250000)⟩, ⟨247, true, (189/1000)⟩, ⟨578, true, (16693/125000)⟩, ⟨57, true, (161407/1000000)⟩, ⟨678, true, (2293/20000)⟩, ⟨346, true, (14699/100000)⟩, ⟨246, true, (125753/1000000)⟩, ⟨256, true, (101257/1000000)⟩, ⟨79, true, (157737/1000000)⟩, ⟨168, true, (102051/1000000)⟩, ⟨137, true, (191427/1000000)⟩, ⟨169, true, (6407/62500)⟩, ⟨59, true, (108409/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨468, true, (35311/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (11033/100000)⟩, ⟨138, true, (50981/500000)⟩, ⟨389, true, (103013/1000000)⟩, ⟨38, true, (48707/500000)⟩, ⟨69, true, (121219/1000000)⟩, ⟨15, true, (53971/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375667/500000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 27, 28, 31, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 71, 72, 74, 75, 78, 79, 82, 83, 84, 86, 87, 90, 91, 92, 94, 95, 97, 99, 101, 103, 105, 106, 107, 108, 109, 111, 115, 116, 118, 119, 120, 121, 122, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4, 67, 69, 58, 6, 50, 35], ⟨179, true, (58723/500000)⟩⟩, ⟨.polynomial 41, [61, 76, 28, 4, 84, 50, 44], ⟨167, true, (47247/500000)⟩⟩, ⟨.polynomial 42, [24, 77, 20, 5, 83, 51, 45], ⟨679, true, (51911/500000)⟩⟩, ⟨.polynomial 43, [22, 17, 82, 59, 28, 51, 46], ⟨789, true, (101841/1000000)⟩⟩, ⟨.polynomial 44, [90, 30, 69], ⟨29, true, (307219/1000000)⟩⟩, ⟨.polynomial 45, [87, 85, 16], ⟨34, true, (33299/100000)⟩⟩, ⟨.polynomial 46, [49, 15, 10], ⟨37, false, (568977/1000000)⟩⟩, ⟨.polynomial 47, [89, 82, 10], ⟨37, true, (167187/500000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (167187/500000)⟩, ⟨37, false, (568977/1000000)⟩, ⟨34, true, (33299/100000)⟩, ⟨29, true, (307219/1000000)⟩, ⟨789, true, (101841/1000000)⟩, ⟨679, true, (51911/500000)⟩, ⟨167, true, (47247/500000)⟩, ⟨179, true, (58723/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 17, 63], ⟨45, true, (80201/200000)⟩⟩, ⟨.polynomial 49, [89, 83, 29], ⟨48, true, (81811/250000)⟩⟩, ⟨.polynomial 50, [19, 48, 18], ⟨78, false, (290637/500000)⟩⟩, ⟨.polynomial 51, [89, 85, 26], ⟨18, true, (288051/1000000)⟩⟩, ⟨.polynomial 52, [87, 86, 22], ⟨78, true, (6013/20000)⟩⟩, ⟨.polynomial 53, [19, 82, 17], ⟨235, true, (236383/500000)⟩⟩, ⟨.polynomial 54, [21, 83, 69], ⟨245, true, (3/8)⟩⟩, ⟨.polynomial 55, [83, 81, 13], ⟨127, true, (140247/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (140247/500000)⟩, ⟨245, true, (3/8)⟩, ⟨235, true, (236383/500000)⟩, ⟨78, true, (6013/20000)⟩, ⟨18, true, (288051/1000000)⟩, ⟨78, false, (290637/500000)⟩, ⟨48, true, (81811/250000)⟩, ⟨45, true, (80201/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [84, 81, 33], ⟨129, true, (4508/15625)⟩⟩, ⟨.polynomial 57, [21, 20, 66], ⟨356, true, (48301/125000)⟩⟩, ⟨.polynomial 58, [34, 74, 17], ⟨139, true, (401873/1000000)⟩⟩, ⟨.polynomial 59, [22, 75, 16], ⟨369, true, (86299/250000)⟩⟩, ⟨.polynomial 60, [72, 71, 19], ⟨149, true, (151723/500000)⟩⟩, ⟨.polynomial 61, [21, 20, 17], ⟨189, true, (75013/200000)⟩⟩, ⟨.polynomial 62, [32, 19, 18], ⟨689, true, (320313/1000000)⟩⟩, ⟨.polynomial 63, [108, 12], ⟨28, true, (12047/100000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (12047/100000)⟩, ⟨689, true, (320313/1000000)⟩, ⟨189, true, (75013/200000)⟩, ⟨149, true, (151723/500000)⟩, ⟨369, true, (86299/250000)⟩, ⟨139, true, (401873/1000000)⟩, ⟨356, true, (48301/125000)⟩, ⟨129, true, (4508/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [10, 57], ⟨234, true, (153891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 37, 105, 111, 102, 9, 77], ⟨167, true, (11827/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [71, 91, 52, 112, 20, 1, 87], ⟨346, true, (194449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 92, 53, 113, 36, 96, 75], ⟨567, true, (20899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [72, 1, 108, 110, 112, 19], ⟨56, true, (24511/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 11, 0, 111, 19, 91, 83], ⟨468, true, (98197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 34, 39, 22, 111, 48], ⟨79, true, (33873/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 90, 109, 113, 18, 88, 31], ⟨678, true, (131333/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (131333/1000000)⟩, ⟨79, true, (33873/200000)⟩, ⟨468, true, (98197/500000)⟩, ⟨56, true, (24511/200000)⟩, ⟨567, true, (20899/200000)⟩, ⟨346, true, (194449/1000000)⟩, ⟨167, true, (11827/100000)⟩, ⟨234, true, (153891/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (131333/1000000)⟩, ⟨79, true, (33873/200000)⟩, ⟨468, true, (98197/500000)⟩, ⟨567, true, (20899/200000)⟩, ⟨167, true, (11827/100000)⟩, ⟨234, true, (153891/1000000)⟩, ⟨28, true, (12047/100000)⟩, ⟨689, true, (320313/1000000)⟩, ⟨189, true, (75013/200000)⟩, ⟨149, true, (151723/500000)⟩, ⟨369, true, (86299/250000)⟩, ⟨139, true, (401873/1000000)⟩, ⟨129, true, (4508/15625)⟩, ⟨245, true, (3/8)⟩, ⟨235, true, (236383/500000)⟩, ⟨78, true, (6013/20000)⟩, ⟨18, true, (288051/1000000)⟩, ⟨48, true, (81811/250000)⟩, ⟨37, true, (167187/500000)⟩, ⟨37, false, (568977/1000000)⟩, ⟨29, true, (307219/1000000)⟩, ⟨157, true, (61463/500000)⟩, ⟨47, true, (73299/500000)⟩, ⟨367, true, (74187/500000)⟩, ⟨357, true, (72517/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨237, true, (58683/250000)⟩, ⟨247, true, (189/1000)⟩, ⟨57, true, (161407/1000000)⟩, ⟨256, true, (101257/1000000)⟩, ⟨168, true, (102051/1000000)⟩, ⟨137, true, (191427/1000000)⟩, ⟨59, true, (108409/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (11033/100000)⟩, ⟨138, true, (50981/500000)⟩, ⟨389, true, (103013/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨239, false, (375667/500000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 25, 27, 33, 34, 35, 36, 37, 38, 39, 41, 45, 47, 48, 50, 51, 53, 54, 55, 56, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 84, 85, 86, 88, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [19, 23, 75, 81, 83, 28], ⟨56, true, (139817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [20, 24, 76, 82, 81, 2], ⟨69, true, (70559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [21, 25, 77, 83, 34, 37, 57], ⟨569, true, (1997/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [53, 13, 1, 84, 81, 36, 37], ⟨568, true, (344599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 64, 5, 22, 82, 37, 38], ⟨578, true, (167631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [53, 7, 79, 84, 81, 14, 13], ⟨169, true, (77179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 2, 80, 5, 91, 20, 77], ⟨236, true, (133307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [54, 3, 81, 6, 57, 42, 44], ⟨369, false, (587417/1000000)⟩⟩]
def state9 : List Endpoint := [⟨369, false, (587417/1000000)⟩, ⟨236, true, (133307/1000000)⟩, ⟨169, true, (77179/500000)⟩, ⟨578, true, (167631/1000000)⟩, ⟨568, true, (344599/1000000)⟩, ⟨569, true, (1997/20000)⟩, ⟨69, true, (70559/500000)⟩, ⟨56, true, (139817/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [55, 3, 23, 36, 55], ⟨78, false, (547187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [0, 9, 83, 84, 37, 87], ⟨56, true, (29077/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [1, 10, 84, 85, 11, 83], ⟨69, true, (146737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [55, 35, 80, 37, 31, 91, 43], ⟨79, true, (21927/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 36, 81, 38, 24, 23, 68], ⟨179, true, (42243/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 37, 82, 39, 79, 23, 10], ⟨679, true, (31589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [57, 74, 39, 40, 68, 67], ⟨27, false, (459181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [58, 75, 40, 41, 28, 80, 73], ⟨457, true, (66923/500000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (66923/500000)⟩, ⟨27, false, (459181/1000000)⟩, ⟨679, true, (31589/250000)⟩, ⟨179, true, (42243/250000)⟩, ⟨79, true, (21927/100000)⟩, ⟨69, true, (146737/1000000)⟩, ⟨56, true, (29077/200000)⟩, ⟨78, false, (547187/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 10, 82, 84, 21, 80, 78], ⟨346, true, (210453/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 11, 83, 85, 88, 53, 54], ⟨368, true, (96099/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [59, 5, 78, 49, 80, 27], ⟨479, true, (93829/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [11, 5, 79, 42, 101, 96, 95], ⟨17, true, (133009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 41, 77, 4, 25, 34, 92], ⟨237, true, (47287/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 8, 2, 78, 100, 98, 10], ⟨67, true, (102421/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 9, 3, 79, 39, 38, 95], ⟨78, true, (5808/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [62, 10, 4, 80, 87, 34], ⟨137, true, (4199/20000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (4199/20000)⟩, ⟨78, true, (5808/15625)⟩, ⟨67, true, (102421/1000000)⟩, ⟨237, true, (47287/200000)⟩, ⟨17, true, (133009/1000000)⟩, ⟨479, true, (93829/1000000)⟩, ⟨368, true, (96099/1000000)⟩, ⟨346, true, (210453/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [63, 11, 5, 81, 7, 85, 34], ⟨367, true, (87317/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [64, 12, 6, 82, 88, 61, 62], ⟨378, true, (4817/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 13, 7, 83, 28, 56, 33], ⟨678, true, (170373/1000000)⟩⟩, ⟨.polynomial 65, [111, 17, 56], ⟨25, true, (169821/500000)⟩⟩, ⟨.polynomial 66, [112, 6, 95], ⟨27, true, (288421/1000000)⟩⟩, ⟨.polynomial 1, [110, 108, 12], ⟨34, true, (396453/1000000)⟩⟩, ⟨.polynomial 67, [111, 8, 5], ⟨37, true, (74011/200000)⟩⟩, ⟨.polynomial 68, [81, 19, 91], ⟨37, false, (131509/250000)⟩⟩]
def state12 : List Endpoint := [⟨37, false, (131509/250000)⟩, ⟨37, true, (74011/200000)⟩, ⟨34, true, (396453/1000000)⟩, ⟨27, true, (288421/1000000)⟩, ⟨25, true, (169821/500000)⟩, ⟨678, true, (170373/1000000)⟩, ⟨378, true, (4817/50000)⟩, ⟨367, true, (87317/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, false, (131509/250000)⟩, ⟨37, true, (74011/200000)⟩, ⟨34, true, (396453/1000000)⟩, ⟨27, true, (288421/1000000)⟩, ⟨25, true, (169821/500000)⟩, ⟨678, true, (170373/1000000)⟩, ⟨378, true, (4817/50000)⟩, ⟨367, true, (87317/500000)⟩, ⟨137, true, (4199/20000)⟩, ⟨78, true, (5808/15625)⟩, ⟨67, true, (102421/1000000)⟩, ⟨237, true, (47287/200000)⟩, ⟨17, true, (133009/1000000)⟩, ⟨479, true, (93829/1000000)⟩, ⟨368, true, (96099/1000000)⟩, ⟨457, true, (66923/500000)⟩, ⟨27, false, (459181/1000000)⟩, ⟨679, true, (31589/250000)⟩, ⟨179, true, (42243/250000)⟩, ⟨79, true, (21927/100000)⟩, ⟨236, true, (133307/1000000)⟩, ⟨169, true, (77179/500000)⟩, ⟨578, true, (167631/1000000)⟩, ⟨468, true, (98197/500000)⟩, ⟨567, true, (20899/200000)⟩, ⟨167, true, (11827/100000)⟩, ⟨28, true, (12047/100000)⟩, ⟨157, true, (61463/500000)⟩, ⟨47, true, (73299/500000)⟩, ⟨357, true, (72517/500000)⟩, ⟨279, true, (28267/200000)⟩, ⟨247, true, (189/1000)⟩, ⟨57, true, (161407/1000000)⟩, ⟨59, true, (108409/1000000)⟩, ⟨389, true, (103013/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨239, false, (375667/500000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 25, 26, 27, 34, 35, 36, 38, 53, 54, 56, 57, 59, 60, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [28, 32, 15], ⟨45, true, (441851/1000000)⟩⟩, ⟨.polynomial 70, [74, 71, 24], ⟨48, true, (191197/500000)⟩⟩, ⟨.polynomial 71, [34, 11, 24], ⟨58, true, (2803/4000)⟩⟩, ⟨.polynomial 72, [23, 68, 61], ⟨123, true, (319307/1000000)⟩⟩, ⟨.polynomial 73, [15, 34, 61], ⟨239, true, (47077/100000)⟩⟩, ⟨.polynomial 74, [36, 35, 18], ⟨249, true, (106041/250000)⟩⟩, ⟨.polynomial 75, [71, 69, 27], ⟨129, true, (170179/500000)⟩⟩, ⟨.polynomial 76, [36, 14, 31], ⟨356, true, (424163/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (424163/1000000)⟩, ⟨129, true, (170179/500000)⟩, ⟨249, true, (106041/250000)⟩, ⟨239, true, (47077/100000)⟩, ⟨123, true, (319307/1000000)⟩, ⟨58, true, (2803/4000)⟩, ⟨48, true, (191197/500000)⟩, ⟨45, true, (441851/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [16, 65, 26], ⟨139, true, (235961/500000)⟩⟩, ⟨.polynomial 78, [16, 66, 26], ⟨369, true, (39399/100000)⟩⟩, ⟨.polynomial 79, [25, 64, 37], ⟨145, true, (87443/250000)⟩⟩, ⟨.polynomial 2, [65, 24, 29], ⟨149, true, (355801/1000000)⟩⟩, ⟨.polynomial 80, [36, 34, 17], ⟨568, true, (442499/1000000)⟩⟩, ⟨.polynomial 81, [90, 23, 88, 45, 13], ⟨56, true, (163659/1000000)⟩⟩, ⟨.polynomial 82, [89, 33, 88, 24, 14], ⟨69, true, (173889/1000000)⟩⟩, ⟨.polynomial 83, [94, 49, 89, 83, 55], ⟨38, true, (49327/500000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (49327/500000)⟩, ⟨69, true, (173889/1000000)⟩, ⟨56, true, (163659/1000000)⟩, ⟨568, true, (442499/1000000)⟩, ⟨149, true, (355801/1000000)⟩, ⟨145, true, (87443/250000)⟩, ⟨369, true, (39399/100000)⟩, ⟨139, true, (235961/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [0, 75, 90, 76, 65], ⟨389, true, (20667/200000)⟩⟩, ⟨.polynomial 8, [13, 77, 85, 78, 59], ⟨138, true, (21539/200000)⟩⟩, ⟨.polynomial 11, [95, 73, 51, 80, 64], ⟨359, true, (14139/125000)⟩⟩, ⟨.polynomial 12, [16, 74, 52, 75, 65], ⟨589, true, (5453/50000)⟩⟩, ⟨.polynomial 13, [96, 8, 91, 81, 58], ⟨14, true, (50721/250000)⟩⟩, ⟨.polynomial 84, [82, 39, 12, 75, 57], ⟨137, true, (27779/125000)⟩⟩, ⟨.polynomial 16, [6, 78, 19, 82, 67], ⟨358, true, (12449/125000)⟩⟩, ⟨.polynomial 18, [97, 76, 94, 4, 61], ⟨59, true, (6799/62500)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (6799/62500)⟩, ⟨358, true, (12449/125000)⟩, ⟨137, true, (27779/125000)⟩, ⟨14, true, (50721/250000)⟩, ⟨589, true, (5453/50000)⟩, ⟨359, true, (14139/125000)⟩, ⟨138, true, (21539/200000)⟩, ⟨389, true, (20667/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [18, 77, 17, 79, 60], ⟨259, true, (26809/200000)⟩⟩, ⟨.polynomial 86, [84, 78, 16, 80, 61], ⟨359, true, (120639/1000000)⟩⟩, ⟨.polynomial 87, [50, 24, 48, 99, 13, 54, 72], ⟨678, true, (174517/1000000)⟩⟩, ⟨.polynomial 88, [85, 36, 41, 39, 9, 37, 27], ⟨168, true, (110983/1000000)⟩⟩, ⟨.polynomial 89, [94, 97, 80, 54, 3, 37, 72], ⟨279, true, (14331/100000)⟩⟩, ⟨.polynomial 90, [28, 43, 85, 104, 27, 21, 73], ⟨346, true, (243439/1000000)⟩⟩, ⟨.polynomial 30, [34, 87, 96, 104, 33, 4, 70], ⟨57, true, (87127/500000)⟩⟩, ⟨.polynomial 91, [10, 21, 103, 90, 104, 22, 78], ⟨146, true, (42921/250000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (42921/250000)⟩, ⟨57, true, (87127/500000)⟩, ⟨346, true, (243439/1000000)⟩, ⟨279, true, (14331/100000)⟩, ⟨168, true, (110983/1000000)⟩, ⟨678, true, (174517/1000000)⟩, ⟨359, true, (120639/1000000)⟩, ⟨259, true, (26809/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [105, 15, 102, 91, 30, 22, 79], ⟨468, true, (5379/25000)⟩⟩, ⟨.polynomial 93, [1, 90, 58, 92, 87, 23, 71], ⟨467, true, (11329/100000)⟩⟩, ⟨.polynomial 33, [91, 101, 5, 95, 29, 88, 70], ⟨237, true, (2841/10000)⟩⟩, ⟨.polynomial 34, [101, 23, 87, 102, 10, 89, 72], ⟨279, true, (399/2500)⟩⟩, ⟨.polynomial 35, [88, 97, 93, 25, 10, 90, 72], ⟨357, true, (159251/1000000)⟩⟩, ⟨.polynomial 36, [54, 98, 94, 5, 27, 91, 73], ⟨367, true, (203489/1000000)⟩⟩, ⟨.polynomial 38, [34, 90, 29, 104, 31, 1, 78], ⟨157, true, (170079/1000000)⟩⟩, ⟨.polynomial 39, [95, 51, 36, 93, 37, 0, 85], ⟨178, true, (206633/1000000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (206633/1000000)⟩, ⟨157, true, (170079/1000000)⟩, ⟨367, true, (203489/1000000)⟩, ⟨357, true, (159251/1000000)⟩, ⟨279, true, (399/2500)⟩, ⟨237, true, (2841/10000)⟩, ⟨467, true, (11329/100000)⟩, ⟨468, true, (5379/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨178, true, (206633/1000000)⟩, ⟨157, true, (170079/1000000)⟩, ⟨367, true, (203489/1000000)⟩, ⟨357, true, (159251/1000000)⟩, ⟨279, true, (399/2500)⟩, ⟨237, true, (2841/10000)⟩, ⟨467, true, (11329/100000)⟩, ⟨468, true, (5379/25000)⟩, ⟨57, true, (87127/500000)⟩, ⟨346, true, (243439/1000000)⟩, ⟨168, true, (110983/1000000)⟩, ⟨678, true, (174517/1000000)⟩, ⟨259, true, (26809/200000)⟩, ⟨59, true, (6799/62500)⟩, ⟨358, true, (12449/125000)⟩, ⟨137, true, (27779/125000)⟩, ⟨589, true, (5453/50000)⟩, ⟨138, true, (21539/200000)⟩, ⟨389, true, (20667/200000)⟩, ⟨38, true, (49327/500000)⟩, ⟨69, true, (173889/1000000)⟩, ⟨56, true, (163659/1000000)⟩, ⟨139, true, (235961/500000)⟩, ⟨58, true, (2803/4000)⟩, ⟨45, true, (441851/1000000)⟩, ⟨37, false, (131509/250000)⟩, ⟨37, true, (74011/200000)⟩, ⟨34, true, (396453/1000000)⟩, ⟨378, true, (4817/50000)⟩, ⟨78, true, (5808/15625)⟩, ⟨67, true, (102421/1000000)⟩, ⟨457, true, (66923/500000)⟩, ⟨27, false, (459181/1000000)⟩, ⟨679, true, (31589/250000)⟩, ⟨179, true, (42243/250000)⟩, ⟨79, true, (21927/100000)⟩, ⟨578, true, (167631/1000000)⟩, ⟨567, true, (20899/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨239, false, (375667/500000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 31, 37, 39, 40, 41, 42, 46, 49, 50, 55, 56, 57, 58, 59, 62, 64, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 115, 116, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [72, 34, 2, 69, 30, 22, 25], ⟨169, true, (157733/1000000)⟩⟩, ⟨.polynomial 95, [28, 53, 63, 36, 25, 58, 50], ⟨479, true, (120261/1000000)⟩⟩, ⟨.polynomial 43, [16, 37, 25, 59, 21, 54, 51], ⟨789, true, (109869/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 12], ⟨34, true, (429439/1000000)⟩⟩, ⟨.polynomial 96, [53, 76, 25], ⟨356, false, (618759/1000000)⟩⟩, ⟨.polynomial 46, [31, 13, 8], ⟨35, true, (17589/25000)⟩⟩, ⟨.polynomial 47, [31, 36, 8], ⟨36, false, (110063/500000)⟩⟩, ⟨.polynomial 47, [79, 37, 9], ⟨37, true, (39891/100000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (39891/100000)⟩, ⟨36, false, (110063/500000)⟩, ⟨35, true, (17589/25000)⟩, ⟨356, false, (618759/1000000)⟩, ⟨34, true, (429439/1000000)⟩, ⟨789, true, (109869/1000000)⟩, ⟨479, true, (120261/1000000)⟩, ⟨169, true, (157733/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [0, 43, 65], ⟨39, true, (35559/50000)⟩⟩, ⟨.polynomial 97, [1, 57, 44], ⟨379, false, (110063/500000)⟩⟩, ⟨.polynomial 49, [81, 78, 17], ⟨48, true, (10029/25000)⟩⟩, ⟨.polynomial 50, [19, 40, 47], ⟨58, true, (713597/1000000)⟩⟩, ⟨.polynomial 50, [20, 58, 41], ⟨578, false, (330259/1000000)⟩⟩, ⟨.polynomial 51, [83, 81, 23], ⟨18, true, (296983/1000000)⟩⟩, ⟨.polynomial 98, [43, 49, 11], ⟨89, true, (700851/1000000)⟩⟩, ⟨.polynomial 99, [20, 19, 72], ⟨239, true, (5367/10000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (5367/10000)⟩, ⟨89, true, (700851/1000000)⟩, ⟨18, true, (296983/1000000)⟩, ⟨578, false, (330259/1000000)⟩, ⟨58, true, (713597/1000000)⟩, ⟨48, true, (10029/25000)⟩, ⟨379, false, (110063/500000)⟩, ⟨39, true, (35559/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [81, 79, 15], ⟨129, true, (343733/1000000)⟩⟩, ⟨.polynomial 100, [20, 32, 18], ⟨135, true, (275781/500000)⟩⟩, ⟨.polynomial 57, [21, 20, 55], ⟨356, true, (93447/200000)⟩⟩, ⟨.polynomial 58, [34, 76, 53], ⟨139, true, (121051/250000)⟩⟩, ⟨.polynomial 59, [22, 77, 53], ⟨369, true, (84569/200000)⟩⟩, ⟨.polynomial 101, [52, 75, 22], ⟨145, true, (15877/40000)⟩⟩, ⟨.polynomial 102, [53, 28, 59], ⟨456, true, (351631/1000000)⟩⟩, ⟨.polynomial 61, [23, 57, 20], ⟨189, true, (242737/500000)⟩⟩]
def state20 : List Endpoint := [⟨189, true, (242737/500000)⟩, ⟨456, true, (351631/1000000)⟩, ⟨145, true, (15877/40000)⟩, ⟨369, true, (84569/200000)⟩, ⟨139, true, (121051/250000)⟩, ⟨356, true, (93447/200000)⟩, ⟨135, true, (275781/500000)⟩, ⟨129, true, (343733/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [35, 57, 21], ⟨689, true, (205371/500000)⟩⟩, ⟨.polynomial 103, [2, 20], ⟨345, true, (138947/1000000)⟩⟩, ⟨.polynomial 104, [4], ⟨134, false, (24123/40000)⟩⟩, ⟨.polynomial 105, [9], ⟨345, false, (224219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [60, 92, 58, 102, 41, 40, 80], ⟨569, true, (105351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 92, 49, 103, 37, 95, 81], ⟨567, true, (53327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [79, 11, 51, 102, 26, 4], ⟨346, true, (60991/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 12, 52, 103, 20, 91, 87], ⟨468, true, (257473/1000000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (257473/1000000)⟩, ⟨346, true, (60991/250000)⟩, ⟨567, true, (53327/500000)⟩, ⟨569, true, (105351/1000000)⟩, ⟨345, false, (224219/500000)⟩, ⟨134, false, (24123/40000)⟩, ⟨345, true, (138947/1000000)⟩, ⟨689, true, (205371/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [81, 35, 40, 24, 51, 78], ⟨78, false, (65347/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [82, 36, 41, 25, 82], ⟨357, false, (151127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [59, 36, 64, 106, 53, 1], ⟨68, false, (99777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [60, 37, 65, 107, 26, 70], ⟨69, true, (88617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 93, 71, 28, 24, 50, 52], ⟨578, true, (172213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 0, 66, 45, 106, 90, 13], ⟨179, true, (3421/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 49, 106, 68, 46, 26], ⟨56, true, (34161/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 50, 107, 69, 88, 5, 53], ⟨356, false, (582433/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, false, (582433/1000000)⟩, ⟨56, true, (34161/200000)⟩, ⟨179, true, (3421/20000)⟩, ⟨578, true, (172213/1000000)⟩, ⟨69, true, (88617/500000)⟩, ⟨68, false, (99777/500000)⟩, ⟨357, false, (151127/500000)⟩, ⟨78, false, (65347/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨356, false, (582433/1000000)⟩, ⟨56, true, (34161/200000)⟩, ⟨179, true, (3421/20000)⟩, ⟨578, true, (172213/1000000)⟩, ⟨69, true, (88617/500000)⟩, ⟨68, false, (99777/500000)⟩, ⟨78, false, (65347/125000)⟩, ⟨468, true, (257473/1000000)⟩, ⟨346, true, (60991/250000)⟩, ⟨567, true, (53327/500000)⟩, ⟨569, true, (105351/1000000)⟩, ⟨345, false, (224219/500000)⟩, ⟨134, false, (24123/40000)⟩, ⟨345, true, (138947/1000000)⟩, ⟨689, true, (205371/500000)⟩, ⟨189, true, (242737/500000)⟩, ⟨456, true, (351631/1000000)⟩, ⟨369, true, (84569/200000)⟩, ⟨139, true, (121051/250000)⟩, ⟨129, true, (343733/1000000)⟩, ⟨239, true, (5367/10000)⟩, ⟨89, true, (700851/1000000)⟩, ⟨18, true, (296983/1000000)⟩, ⟨578, false, (330259/1000000)⟩, ⟨48, true, (10029/25000)⟩, ⟨379, false, (110063/500000)⟩, ⟨39, true, (35559/50000)⟩, ⟨36, false, (110063/500000)⟩, ⟨35, true, (17589/25000)⟩, ⟨34, true, (429439/1000000)⟩, ⟨789, true, (109869/1000000)⟩, ⟨479, true, (120261/1000000)⟩, ⟨157, true, (170079/1000000)⟩, ⟨367, true, (203489/1000000)⟩, ⟨357, true, (159251/1000000)⟩, ⟨279, true, (399/2500)⟩, ⟨237, true, (2841/10000)⟩, ⟨168, true, (110983/1000000)⟩, ⟨678, true, (174517/1000000)⟩, ⟨59, true, (6799/62500)⟩, ⟨358, true, (12449/125000)⟩, ⟨138, true, (21539/200000)⟩, ⟨389, true, (20667/200000)⟩, ⟨38, true, (49327/500000)⟩, ⟨37, false, (131509/250000)⟩, ⟨378, true, (4817/50000)⟩, ⟨67, true, (102421/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨239, false, (375667/500000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨23, false, (208325759183/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 41, 42, 43, 44, 45, 50, 51, 53, 54, 57, 58, 59, 65, 68, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [6, 38, 75, 46, 44, 45], ⟨367, false, (155261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [7, 39, 76, 47, 58, 26, 43], ⟨369, false, (10877/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [8, 40, 77, 48, 57, 25], ⟨568, false, (75929/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 41, 78, 49, 79, 5, 18], ⟨169, true, (183777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [58, 18, 8, 79, 47, 30], ⟨36, true, (95437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 19, 9, 80, 86, 79, 25], ⟨236, true, (140093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [59, 40, 79, 42, 25, 24, 68], ⟨179, true, (194567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [60, 41, 80, 43, 78, 24, 17], ⟨679, true, (69249/500000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (69249/500000)⟩, ⟨179, true, (194567/1000000)⟩, ⟨236, true, (140093/1000000)⟩, ⟨36, true, (95437/1000000)⟩, ⟨169, true, (183777/1000000)⟩, ⟨568, false, (75929/125000)⟩, ⟨369, false, (10877/20000)⟩, ⟨367, false, (155261/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [60, 74, 43, 44, 68, 67], ⟨27, false, (28491/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [60, 5, 80, 81, 83, 50, 51], ⟨368, true, (97089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 19, 43, 44, 38, 11], ⟨57, true, (10971/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 20, 44, 45, 37, 50, 15], ⟨79, true, (237809/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [10, 4, 78, 45, 39, 69], ⟨37, false, (519111/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [11, 5, 79, 46, 92, 90, 89], ⟨17, true, (140367/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [12, 6, 80, 47, 57, 19, 68], ⟨78, false, (64031/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [13, 7, 81, 48, 82, 65], ⟨137, false, (95097/250000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (95097/250000)⟩, ⟨78, false, (64031/125000)⟩, ⟨17, true, (140367/1000000)⟩, ⟨37, false, (519111/1000000)⟩, ⟨79, true, (237809/1000000)⟩, ⟨57, true, (10971/62500)⟩, ⟨368, true, (97089/1000000)⟩, ⟨27, false, (28491/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [14, 8, 82, 49, 29, 32, 80], ⟨457, true, (148927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 49, 80, 0, 28, 29], ⟨347, false, (24689/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [66, 11, 49, 81, 47, 97, 44], ⟨37, true, (204979/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 12, 50, 82, 97, 96, 23], ⟨67, true, (13471/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 13, 51, 83, 44, 42, 41], ⟨78, true, (406007/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [69, 14, 52, 84, 91, 39], ⟨137, true, (122757/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [70, 15, 53, 85, 30, 89, 39], ⟨367, true, (3222/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [71, 16, 54, 86, 92, 64, 65], ⟨378, true, (98143/1000000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (98143/1000000)⟩, ⟨367, true, (3222/15625)⟩, ⟨137, true, (122757/500000)⟩, ⟨78, true, (406007/1000000)⟩, ⟨67, true, (13471/125000)⟩, ⟨37, true, (204979/500000)⟩, ⟨347, false, (24689/62500)⟩, ⟨457, true, (148927/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨378, true, (98143/1000000)⟩, ⟨367, true, (3222/15625)⟩, ⟨137, true, (122757/500000)⟩, ⟨78, true, (406007/1000000)⟩, ⟨67, true, (13471/125000)⟩, ⟨37, true, (204979/500000)⟩, ⟨347, false, (24689/62500)⟩, ⟨457, true, (148927/1000000)⟩, ⟨137, false, (95097/250000)⟩, ⟨78, false, (64031/125000)⟩, ⟨17, true, (140367/1000000)⟩, ⟨37, false, (519111/1000000)⟩, ⟨79, true, (237809/1000000)⟩, ⟨57, true, (10971/62500)⟩, ⟨368, true, (97089/1000000)⟩, ⟨27, false, (28491/62500)⟩, ⟨679, true, (69249/500000)⟩, ⟨179, true, (194567/1000000)⟩, ⟨236, true, (140093/1000000)⟩, ⟨36, true, (95437/1000000)⟩, ⟨568, false, (75929/125000)⟩, ⟨369, false, (10877/20000)⟩, ⟨367, false, (155261/500000)⟩, ⟨578, true, (172213/1000000)⟩, ⟨468, true, (257473/1000000)⟩, ⟨567, true, (53327/500000)⟩, ⟨134, false, (24123/40000)⟩, ⟨345, true, (138947/1000000)⟩, ⟨689, true, (205371/500000)⟩, ⟨789, true, (109869/1000000)⟩, ⟨479, true, (120261/1000000)⟩, ⟨157, true, (170079/1000000)⟩, ⟨357, true, (159251/1000000)⟩, ⟨168, true, (110983/1000000)⟩, ⟨59, true, (6799/62500)⟩, ⟨358, true, (12449/125000)⟩, ⟨38, true, (49327/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 31, 33, 36, 37, 38, 54, 55, 56, 58, 61, 63, 64, 67, 71, 72, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 17, 30, 47, 24, 33, 28], ⟨678, true, (8691/40000)⟩⟩, ⟨.polynomial 106, [12, 7], ⟨34, false, (74811/100000)⟩⟩, ⟨.polynomial 107, [7, 15, 34], ⟨35, true, (148949/200000)⟩⟩, ⟨.polynomial 108, [22, 64, 54], ⟨13, true, (281437/1000000)⟩⟩, ⟨.polynomial 68, [9, 16, 54], ⟨39, true, (740767/1000000)⟩⟩, ⟨.polynomial 68, [48, 17, 55], ⟨37, false, (507497/1000000)⟩⟩, ⟨.polynomial 68, [49, 11, 56], ⟨79, false, (83837/250000)⟩⟩, ⟨.polynomial 71, [20, 10, 30], ⟨58, true, (188439/250000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (188439/250000)⟩, ⟨79, false, (83837/250000)⟩, ⟨37, false, (507497/1000000)⟩, ⟨39, true, (740767/1000000)⟩, ⟨13, true, (281437/1000000)⟩, ⟨35, true, (148949/200000)⟩, ⟨34, false, (74811/100000)⟩, ⟨678, true, (8691/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 109, [12, 67, 7], ⟨78, true, (418043/1000000)⟩⟩, ⟨.polynomial 109, [18, 13, 68], ⟨678, false, (7787/25000)⟩⟩, ⟨.polynomial 110, [1, 22, 39], ⟨89, true, (765721/1000000)⟩⟩, ⟨.polynomial 72, [29, 67, 62], ⟨123, true, (326093/1000000)⟩⟩, ⟨.polynomial 111, [44, 14, 43], ⟨135, true, (143711/250000)⟩⟩, ⟨.polynomial 76, [45, 14, 38], ⟨356, true, (472113/1000000)⟩⟩, ⟨.polynomial 77, [16, 64, 31], ⟨139, true, (533081/1000000)⟩⟩, ⟨.polynomial 78, [16, 65, 31], ⟨369, true, (218853/500000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (218853/500000)⟩, ⟨139, true, (533081/1000000)⟩, ⟨356, true, (472113/1000000)⟩, ⟨135, true, (143711/250000)⟩, ⟨123, true, (326093/1000000)⟩, ⟨89, true, (765721/1000000)⟩, ⟨678, false, (7787/25000)⟩, ⟨78, true, (418043/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 79, [23, 63, 47], ⟨145, true, (206003/500000)⟩⟩, ⟨.polynomial 80, [42, 40, 16], ⟨568, true, (248071/500000)⟩⟩, ⟨.polynomial 81, [15, 22, 37, 31, 12], ⟨56, true, (95579/500000)⟩⟩, ⟨.polynomial 112, [16, 78, 55, 0, 60], ⟨36, true, (100567/1000000)⟩⟩, ⟨.polynomial 82, [0, 32, 15, 24, 14], ⟨69, true, (51107/250000)⟩⟩, ⟨.polynomial 113, [57, 0, 16, 80, 61], ⟨36, true, (101639/1000000)⟩⟩, ⟨.polynomial 5, [86, 57, 19, 80, 61], ⟨38, true, (104511/1000000)⟩⟩, ⟨.polynomial 114, [20, 76, 0, 50, 21], ⟨358, true, (13999/125000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (13999/125000)⟩, ⟨38, true, (104511/1000000)⟩, ⟨36, true, (101639/1000000)⟩, ⟨69, true, (51107/250000)⟩, ⟨36, true, (100567/1000000)⟩, ⟨56, true, (95579/500000)⟩, ⟨568, true, (248071/500000)⟩, ⟨145, true, (206003/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 115, [12, 0, 82, 11, 63], ⟨138, true, (1497/12500)⟩⟩, ⟨.polynomial 116, [52, 0, 78, 12, 51], ⟨358, true, (58119/500000)⟩⟩, ⟨.polynomial 12, [18, 74, 60, 75, 68], ⟨589, true, (23251/200000)⟩⟩, ⟨.polynomial 117, [23, 74, 37, 81, 35], ⟨14, true, (115193/500000)⟩⟩, ⟨.polynomial 118, [6, 53, 32, 14, 50], ⟨56, true, (99379/500000)⟩⟩, ⟨.polynomial 119, [0, 43, 88, 15, 49], ⟨36, true, (2081/20000)⟩⟩, ⟨.polynomial 120, [34, 12, 89, 55, 20], ⟨56, true, (101751/500000)⟩⟩, ⟨.polynomial 121, [22, 81, 43, 31, 25], ⟨789, true, (30649/250000)⟩⟩]
def state29 : List Endpoint := [⟨789, true, (30649/250000)⟩, ⟨56, true, (101751/500000)⟩, ⟨36, true, (2081/20000)⟩, ⟨56, true, (99379/500000)⟩, ⟨14, true, (115193/500000)⟩, ⟨589, true, (23251/200000)⟩, ⟨358, true, (58119/500000)⟩, ⟨138, true, (1497/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨789, true, (30649/250000)⟩, ⟨56, true, (101751/500000)⟩, ⟨36, true, (2081/20000)⟩, ⟨14, true, (115193/500000)⟩, ⟨589, true, (23251/200000)⟩, ⟨358, true, (58119/500000)⟩, ⟨38, true, (104511/1000000)⟩, ⟨69, true, (51107/250000)⟩, ⟨145, true, (206003/500000)⟩, ⟨369, true, (218853/500000)⟩, ⟨139, true, (533081/1000000)⟩, ⟨89, true, (765721/1000000)⟩, ⟨678, false, (7787/25000)⟩, ⟨78, true, (418043/1000000)⟩, ⟨79, false, (83837/250000)⟩, ⟨39, true, (740767/1000000)⟩, ⟨678, true, (8691/40000)⟩, ⟨67, true, (13471/125000)⟩, ⟨27, false, (28491/62500)⟩, ⟨679, true, (69249/500000)⟩, ⟨568, false, (75929/125000)⟩, ⟨369, false, (10877/20000)⟩, ⟨578, true, (172213/1000000)⟩, ⟨567, true, (53327/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (297191996571/1375000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 5, 6, 9, 11, 15, 16, 17, 21, 22, 23, 25, 27, 31, 36, 47, 48, 52, 53, 55, 57, 69, 70, 73, 75, 76, 77, 78, 79, 80, 82, 84, 86, 87, 89, 91, 92, 93, 94, 95] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 122, [17, 22, 13, 23, 12], ⟨57, true, (8109/40000)⟩⟩, ⟨.polynomial 123, [0, 1, 14, 30, 15], ⟨578, true, (38009/200000)⟩⟩, ⟨.polynomial 124, [41, 6, 13, 32, 26], ⟨59, true, (951/8000)⟩⟩, ⟨.polynomial 125, [0, 22, 10, 32, 17], ⟨569, true, (105787/1000000)⟩⟩, ⟨.polynomial 86, [38, 34, 14, 36, 29], ⟨359, true, (65681/500000)⟩⟩, ⟨.polynomial 91, [8, 14, 45, 39, 46, 15, 32], ⟨146, true, (12713/62500)⟩⟩, ⟨.polynomial 126, [7, 39, 29, 21, 23, 1, 27], ⟨57, true, (206101/1000000)⟩⟩, ⟨.polynomial 35, [36, 42, 40, 15, 2, 38, 32], ⟨357, true, (86021/500000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (86021/500000)⟩, ⟨57, true, (206101/1000000)⟩, ⟨146, true, (12713/62500)⟩, ⟨359, true, (65681/500000)⟩, ⟨569, true, (105787/1000000)⟩, ⟨59, true, (951/8000)⟩, ⟨578, true, (38009/200000)⟩, ⟨57, true, (8109/40000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [27, 43, 41, 2, 17, 39, 33], ⟨367, true, (11337/50000)⟩⟩, ⟨.polynomial 127, [22, 5, 9, 10, 20, 32, 29], ⟨79, true, (124161/500000)⟩⟩, ⟨.polynomial 47, [12, 27, 1], ⟨37, true, (219279/500000)⟩⟩, ⟨.polynomial 97, [0, 38, 44], ⟨79, false, (76687/250000)⟩⟩, ⟨.polynomial 50, [5, 25, 10], ⟨58, true, (814189/1000000)⟩⟩, ⟨.polynomial 128, [1, 31], ⟨29, false, (110661/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [0, 50, 21, 56, 7, 51, 43], ⟨567, true, (11201/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 7, 8, 4, 21, 41], ⟨78, false, (473129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨78, false, (473129/1000000)⟩, ⟨567, true, (11201/100000)⟩, ⟨29, false, (110661/200000)⟩, ⟨58, true, (814189/1000000)⟩, ⟨79, false, (76687/250000)⟩, ⟨37, true, (219279/500000)⟩, ⟨79, true, (124161/500000)⟩, ⟨367, true, (11337/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨78, false, (473129/1000000)⟩, ⟨567, true, (11201/100000)⟩, ⟨58, true, (814189/1000000)⟩, ⟨37, true, (219279/500000)⟩, ⟨79, true, (124161/500000)⟩, ⟨59, true, (951/8000)⟩, ⟨589, true, (23251/200000)⟩, ⟨358, true, (58119/500000)⟩, ⟨678, true, (8691/40000)⟩, ⟨67, true, (13471/125000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 5, 6, 13, 20, 21, 32, 33, 43, 44, 49, 54] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [10, 12, 4, 3, 11, 5], ⟨57, false, (258139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [11, 13, 5, 4, 3, 8, 7], ⟨578, true, (48419/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [2, 10, 15, 11, 1, 0], ⟨567, false, (52243/500000)⟩⟩]
def state32 : List Endpoint := [⟨567, false, (52243/500000)⟩, ⟨578, true, (48419/250000)⟩, ⟨57, false, (258139/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 4) (u := 0) (low := (11201/100000)) (high := (52243/500000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmpm
