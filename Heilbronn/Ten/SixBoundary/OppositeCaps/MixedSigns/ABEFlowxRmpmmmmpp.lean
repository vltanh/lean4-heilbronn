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

/-! The scalar contradiction of the AB/EF route Rmpmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmpp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,3,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩]) ht7 (by rfl)
  let tb21 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨135, false, (437709/500000)⟩, ⟨134, false, (10895578907/12500000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (32670484567/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (9943568511/42968750000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (678487096801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((678487096801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (412780805903/500000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (4,5,9) true (228881091381/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((228881091381/500000000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (733493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((733493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (65860528901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((65860528901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,5,9) true (733493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((733493/1000000))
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
    cap_seed hs (2,5,1) true (20777276967/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20777276967/25000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (9943568511/42968750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-9943568511/42968750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,5,9⟩
def clause : Clause := [[(-1,[24, 59]), (1,[25, 49]), (-1,[29, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(-1,[357, 589]), (1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 1 3 5 7 8
def clause : Clause := [[(-1,[357, 18]), (-1,[578, 13]), (-1,[378, 15]), (1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 9 0 5 1 6
def clause : Clause := [[(-1,[15, 269]), (1,[156, 29]), (-1,[16, 259]), (-1,[56, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := earSupportTerms (1,9,5,4,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 1 0 5 8 9
def clause : Clause := [[(-1,[58, 139]), (-1,[589, 13]), (1,[89, 135]), (-1,[59, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [[(-1,[38, 579]), (1,[389, 57]), (-1,[89, 357]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 8 2 4 1 7
def clause : Clause := [[(-1,[124, 578]), (-1,[147, 258]), (-1,[127, 458]), (1,[247, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(1,[26, 78]), (-1,[27, 68]), (-1,[28, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨8,3,5,1,6⟩
def clause : Clause := [[(-1,[358, 168]), (1,[138, 568]), (-1,[368, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (-1,[378, 689]), (1,[389, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(1,[58, 379]), (-1,[589, 37]), (-1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 7 5 1 8 9
def clause : Clause := [[(-1,[158, 479]), (-1,[189, 457]), (1,[589, 147]), (-1,[159, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C77.terms (by
      have h := p.upper_area.1
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C78.terms (by
      have h := p.upper_area.2
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C79.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C80.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C82.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 82, 73], ⟨256, false, (63/125)⟩⟩, ⟨.polynomial 1, [79, 76, 50], ⟨34, true, (316681/1000000)⟩⟩, ⟨.polynomial 2, [12, 48, 43], ⟨347, false, (37541/100000)⟩⟩, ⟨.polynomial 3, [10, 49, 33], ⟨378, false, (68177/200000)⟩⟩, ⟨.polynomial 4, [7, 45, 39], ⟨579, false, (271763/1000000)⟩⟩, ⟨.polynomial 5, [90, 77, 88, 82, 29], ⟨28, true, (51683/500000)⟩⟩, ⟨.polynomial 6, [90, 77, 87, 82, 32], ⟨49, true, (150417/1000000)⟩⟩, ⟨.polynomial 7, [1, 78, 88, 79, 33], ⟨89, true, (294549/1000000)⟩⟩]
def state0 : List Endpoint := [⟨89, true, (294549/1000000)⟩, ⟨49, true, (150417/1000000)⟩, ⟨28, true, (51683/500000)⟩, ⟨579, false, (271763/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨347, false, (37541/100000)⟩, ⟨34, true, (316681/1000000)⟩, ⟨256, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 76, 79, 77, 26], ⟨15, true, (103271/1000000)⟩⟩, ⟨.polynomial 9, [72, 62, 71, 66, 24], ⟨239, true, (6481/62500)⟩⟩, ⟨.polynomial 10, [72, 58, 70, 60, 15], ⟨234, true, (96621/1000000)⟩⟩, ⟨.polynomial 11, [73, 56, 71, 58, 16], ⟨235, true, (42971/250000)⟩⟩, ⟨.polynomial 12, [86, 51, 5, 52, 34], ⟨489, true, (66543/500000)⟩⟩, ⟨.polynomial 13, [72, 51, 71, 54, 17], ⟨247, true, (124717/1000000)⟩⟩, ⟨.polynomial 14, [73, 51, 72, 53, 18], ⟨249, true, (56367/200000)⟩⟩, ⟨.polynomial 15, [66, 53, 65, 56, 19], ⟨347, true, (118601/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (118601/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨247, true, (124717/1000000)⟩, ⟨489, true, (66543/500000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨239, true, (6481/62500)⟩, ⟨15, true, (103271/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 53, 66, 55, 20], ⟨349, true, (131743/500000)⟩⟩, ⟨.polynomial 17, [67, 53, 65, 55, 14], ⟨148, true, (16439/125000)⟩⟩, ⟨.polynomial 18, [98, 48, 90, 64, 25], ⟨57, true, (5147/25000)⟩⟩, ⟨.polynomial 19, [10, 59, 91, 62, 41], ⟨158, true, (36817/125000)⟩⟩, ⟨.polynomial 20, [96, 54, 11, 59, 24], ⟨59, true, (48707/500000)⟩⟩, ⟨.polynomial 21, [93, 60, 0, 61, 43], ⟨589, true, (293747/1000000)⟩⟩, ⟨.polynomial 22, [13, 0, 94, 56, 23], ⟨59, true, (28731/250000)⟩⟩, ⟨.polynomial 23, [74, 57, 70, 62, 27], ⟨359, true, (131843/500000)⟩⟩]
def state2 : List Endpoint := [⟨359, true, (131843/500000)⟩, ⟨59, true, (28731/250000)⟩, ⟨589, true, (293747/1000000)⟩, ⟨59, true, (48707/500000)⟩, ⟨158, true, (36817/125000)⟩, ⟨57, true, (5147/25000)⟩, ⟨148, true, (16439/125000)⟩, ⟨349, true, (131743/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 54, 70, 4, 31], ⟨157, true, (129347/1000000)⟩⟩, ⟨.polynomial 25, [71, 3, 1, 55, 32], ⟨579, true, (12299/125000)⟩⟩, ⟨.polynomial 26, [88, 60, 79, 73, 40], ⟨139, true, (3567/20000)⟩⟩, ⟨.polynomial 27, [85, 61, 80, 70, 41], ⟨149, true, (36699/250000)⟩⟩, ⟨.polynomial 28, [9, 63, 92, 69, 23], ⟨47, true, (102279/1000000)⟩⟩, ⟨.polynomial 29, [23, 74, 101, 89, 42], ⟨38, true, (111339/1000000)⟩⟩, ⟨.polynomial 30, [0, 8, 22, 75, 50], ⟨389, true, (131113/1000000)⟩⟩, ⟨.polynomial 31, [16, 65, 84, 70, 33], ⟨259, true, (196167/1000000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (196167/1000000)⟩, ⟨389, true, (131113/1000000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨47, true, (102279/1000000)⟩, ⟨149, true, (36699/250000)⟩, ⟨139, true, (3567/20000)⟩, ⟨579, true, (12299/125000)⟩, ⟨157, true, (129347/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 106, 62, 30, 77, 3, 54], ⟨378, true, (121643/1000000)⟩⟩, ⟨.polynomial 33, [79, 102, 63, 112, 0, 24, 40], ⟨17, true, (61167/500000)⟩⟩, ⟨.polynomial 34, [80, 100, 64, 112, 79, 101, 30], ⟨56, true, (6343/50000)⟩⟩, ⟨.polynomial 35, [69, 6, 7, 16, 74, 1, 39], ⟨79, true, (131403/1000000)⟩⟩, ⟨.polynomial 36, [70, 30, 89, 108, 4, 105, 50], ⟨89, true, (155199/500000)⟩⟩, ⟨.polynomial 37, [68, 31, 89, 109, 5, 103, 55], ⟨256, true, (2109/20000)⟩⟩, ⟨.polynomial 38, [83, 120, 110, 99, 8, 0, 62], ⟨268, true, (58389/500000)⟩⟩, ⟨.polynomial 39, [111, 91, 17, 121, 16, 0, 57], ⟨256, true, (120153/1000000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (120153/1000000)⟩, ⟨268, true, (58389/500000)⟩, ⟨256, true, (2109/20000)⟩, ⟨89, true, (155199/500000)⟩, ⟨79, true, (131403/1000000)⟩, ⟨56, true, (6343/50000)⟩, ⟨17, true, (61167/500000)⟩, ⟨378, true, (121643/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 94, 83, 101, 90, 0, 48], ⟨246, true, (119377/1000000)⟩⟩, ⟨.polynomial 41, [21, 93, 19, 95, 75, 2, 40], ⟨189, true, (1301/10000)⟩⟩, ⟨.polynomial 42, [87, 123, 114, 32, 12, 10, 66], ⟨289, true, (98037/500000)⟩⟩, ⟨.polynomial 43, [118, 0, 109, 28, 117, 95, 68], ⟨468, true, (63599/500000)⟩⟩, ⟨.polynomial 44, [35, 96, 114, 12, 9, 97, 69], ⟨156, true, (114277/1000000)⟩⟩, ⟨.polynomial 45, [101, 27, 75, 103, 100, 83, 49], ⟨278, true, (5859/40000)⟩⟩, ⟨.polynomial 46, [92, 28, 76, 96, 91, 84, 50], ⟨378, true, (70179/500000)⟩⟩, ⟨.polynomial 47, [15, 122, 24, 6, 128, 89, 73], ⟨469, true, (31827/200000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (31827/200000)⟩, ⟨378, true, (70179/500000)⟩, ⟨278, true, (5859/40000)⟩, ⟨156, true, (114277/1000000)⟩, ⟨468, true, (63599/500000)⟩, ⟨289, true, (98037/500000)⟩, ⟨189, true, (1301/10000)⟩, ⟨246, true, (119377/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨469, true, (31827/200000)⟩, ⟨378, true, (70179/500000)⟩, ⟨278, true, (5859/40000)⟩, ⟨156, true, (114277/1000000)⟩, ⟨468, true, (63599/500000)⟩, ⟨189, true, (1301/10000)⟩, ⟨256, true, (120153/1000000)⟩, ⟨268, true, (58389/500000)⟩, ⟨89, true, (155199/500000)⟩, ⟨79, true, (131403/1000000)⟩, ⟨56, true, (6343/50000)⟩, ⟨17, true, (61167/500000)⟩, ⟨389, true, (131113/1000000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨149, true, (36699/250000)⟩, ⟨139, true, (3567/20000)⟩, ⟨579, true, (12299/125000)⟩, ⟨157, true, (129347/1000000)⟩, ⟨359, true, (131843/500000)⟩, ⟨59, true, (28731/250000)⟩, ⟨57, true, (5147/25000)⟩, ⟨148, true, (16439/125000)⟩, ⟨349, true, (131743/500000)⟩, ⟨347, true, (118601/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨247, true, (124717/1000000)⟩, ⟨489, true, (66543/500000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨15, true, (103271/1000000)⟩, ⟨28, true, (51683/500000)⟩, ⟨378, false, (68177/200000)⟩, ⟨347, false, (37541/100000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨134, false, (10895578907/12500000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (32670484567/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (236198891991/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 108, 110, 113, 114, 115, 116, 118, 120, 122, 123, 126, 127, 128, 130, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 94, 29, 77, 96, 71, 56], ⟨146, true, (75447/500000)⟩⟩, ⟨.polynomial 49, [93, 68, 9, 71, 20, 69, 34], ⟨47, true, (6137/40000)⟩⟩, ⟨.polynomial 50, [77, 69, 68, 25, 17, 72, 41], ⟨147, true, (93219/1000000)⟩⟩, ⟨.polynomial 51, [68, 29, 65, 3, 67, 70, 39], ⟨678, true, (2321/20000)⟩⟩, ⟨.polynomial 52, [32, 21, 88, 78, 90, 74, 45], ⟨257, true, (5923/62500)⟩⟩, ⟨.polynomial 53, [78, 96, 97, 77, 18, 8, 61], ⟨168, true, (1179/10000)⟩⟩, ⟨.polynomial 54, [75, 17, 98, 3, 99, 23, 60], ⟨178, true, (162549/1000000)⟩⟩, ⟨.polynomial 55, [90, 94, 99, 87, 37, 70, 65], ⟨689, true, (5803/40000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (5803/40000)⟩, ⟨178, true, (162549/1000000)⟩, ⟨168, true, (1179/10000)⟩, ⟨257, true, (5923/62500)⟩, ⟨678, true, (2321/20000)⟩, ⟨147, true, (93219/1000000)⟩, ⟨47, true, (6137/40000)⟩, ⟨146, true, (75447/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [36, 69, 86, 88, 94, 8, 55], ⟨369, true, (21563/200000)⟩⟩, ⟨.polynomial 57, [78, 18, 101, 76, 102, 25, 63], ⟨789, true, (75517/500000)⟩⟩, ⟨.polynomial 58, [89, 70, 85, 77, 88, 26, 47], ⟨379, true, (19531/100000)⟩⟩, ⟨.polynomial 59, [106, 98, 2], ⟨39, true, (58763/200000)⟩⟩, ⟨.polynomial 60, [10, 32, 82], ⟨45, true, (90461/200000)⟩⟩, ⟨.polynomial 61, [107, 101, 17], ⟨48, true, (156599/500000)⟩⟩, ⟨.polynomial 62, [34, 66, 76], ⟨78, false, (115469/200000)⟩⟩, ⟨.polynomial 63, [106, 103, 9], ⟨18, true, (3039/10000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (3039/10000)⟩, ⟨78, false, (115469/200000)⟩, ⟨48, true, (156599/500000)⟩, ⟨45, true, (90461/200000)⟩, ⟨39, true, (58763/200000)⟩, ⟨379, true, (19531/100000)⟩, ⟨789, true, (75517/500000)⟩, ⟨369, true, (21563/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [105, 104, 12], ⟨78, true, (6041/20000)⟩⟩, ⟨.polynomial 65, [105, 104, 9], ⟨89, true, (13243/40000)⟩⟩, ⟨.polynomial 66, [43, 13, 88], ⟨245, true, (62497/200000)⟩⟩, ⟨.polynomial 67, [14, 21, 81], ⟨258, true, (334243/1000000)⟩⟩, ⟨.polynomial 68, [102, 27, 14], ⟨128, true, (163839/500000)⟩⟩, ⟨.polynomial 69, [44, 95, 91], ⟨345, true, (304601/1000000)⟩⟩, ⟨.polynomial 70, [96, 23, 84], ⟨358, true, (163179/500000)⟩⟩, ⟨.polynomial 71, [93, 20, 40], ⟨145, true, (157783/500000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (157783/500000)⟩, ⟨358, true, (163179/500000)⟩, ⟨345, true, (304601/1000000)⟩, ⟨128, true, (163839/500000)⟩, ⟨258, true, (334243/1000000)⟩, ⟨245, true, (62497/200000)⟩, ⟨89, true, (13243/40000)⟩, ⟨78, true, (6041/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [94, 91, 40], ⟨459, true, (35549/125000)⟩⟩, ⟨.polynomial 73, [42, 87, 18], ⟨158, true, (6014/15625)⟩⟩, ⟨.polynomial 74, [88, 42, 16], ⟨589, true, (171213/500000)⟩⟩, ⟨.polynomial 75, [13, 86], ⟨248, true, (2039/20000)⟩⟩, ⟨.polynomial 76, [106, 60], ⟨137, true, (138593/500000)⟩⟩, ⟨.polynomial 77, [5], ⟨134, false, (342217/500000)⟩⟩, ⟨.polynomial 78, [8], ⟨135, false, (695399/1000000)⟩⟩, ⟨.polynomial 79, [], ⟨348, false, (249/1000)⟩⟩]
def state9 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨135, false, (695399/1000000)⟩, ⟨134, false, (342217/500000)⟩, ⟨137, true, (138593/500000)⟩, ⟨248, true, (2039/20000)⟩, ⟨589, true, (171213/500000)⟩, ⟨158, true, (6014/15625)⟩, ⟨459, true, (35549/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 80, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [91, 39, 43, 131, 123, 114, 99], ⟨169, true, (127197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 114, 121, 132, 131, 61, 52], ⟨356, true, (59453/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [92, 115, 122, 133, 127, 15, 8], ⟨568, true, (15843/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [93, 116, 123, 134, 19, 38, 26], ⟨678, true, (34677/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [93, 2, 47, 132, 23, 113, 106], ⟨468, true, (152817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [93, 110, 129, 133, 25, 16, 14], ⟨456, true, (81773/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [94, 111, 130, 134, 59, 113, 56], ⟨567, true, (114153/1000000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (114153/1000000)⟩, ⟨456, true, (81773/250000)⟩, ⟨468, true, (152817/1000000)⟩, ⟨678, true, (34677/200000)⟩, ⟨568, true, (15843/40000)⟩, ⟨356, true, (59453/250000)⟩, ⟨169, true, (127197/1000000)⟩, ⟨458, false, (249/1000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨567, true, (114153/1000000)⟩, ⟨456, true, (81773/250000)⟩, ⟨468, true, (152817/1000000)⟩, ⟨678, true, (34677/200000)⟩, ⟨568, true, (15843/40000)⟩, ⟨356, true, (59453/250000)⟩, ⟨169, true, (127197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (695399/1000000)⟩, ⟨134, false, (342217/500000)⟩, ⟨137, true, (138593/500000)⟩, ⟨248, true, (2039/20000)⟩, ⟨589, true, (171213/500000)⟩, ⟨158, true, (6014/15625)⟩, ⟨459, true, (35549/125000)⟩, ⟨145, true, (157783/500000)⟩, ⟨358, true, (163179/500000)⟩, ⟨345, true, (304601/1000000)⟩, ⟨128, true, (163839/500000)⟩, ⟨258, true, (334243/1000000)⟩, ⟨245, true, (62497/200000)⟩, ⟨89, true, (13243/40000)⟩, ⟨78, true, (6041/20000)⟩, ⟨18, true, (3039/10000)⟩, ⟨78, false, (115469/200000)⟩, ⟨45, true, (90461/200000)⟩, ⟨39, true, (58763/200000)⟩, ⟨379, true, (19531/100000)⟩, ⟨789, true, (75517/500000)⟩, ⟨168, true, (1179/10000)⟩, ⟨257, true, (5923/62500)⟩, ⟨147, true, (93219/1000000)⟩, ⟨47, true, (6137/40000)⟩, ⟨146, true, (75447/500000)⟩, ⟨189, true, (1301/10000)⟩, ⟨256, true, (120153/1000000)⟩, ⟨389, true, (131113/1000000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨149, true, (36699/250000)⟩, ⟨359, true, (131843/500000)⟩, ⟨59, true, (28731/250000)⟩, ⟨57, true, (5147/25000)⟩, ⟨148, true, (16439/125000)⟩, ⟨349, true, (131743/500000)⟩, ⟨347, true, (118601/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨247, true, (124717/1000000)⟩, ⟨235, true, (42971/250000)⟩, ⟨234, true, (96621/1000000)⟩, ⟨15, true, (103271/1000000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 34, 35, 37, 38, 39, 45, 46, 52, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 102, 106, 107, 108, 109, 110, 112, 114, 115, 116, 118, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 138, 139] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 82, 97, 100, 22, 37, 35], ⟨689, true, (39683/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [72, 82, 43, 34, 39, 86, 18], ⟨378, true, (921/6250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [72, 4, 96, 101, 28, 100], ⟨56, true, (142809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [73, 5, 97, 102, 53, 19, 17], ⟨156, true, (41201/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [74, 6, 98, 103, 45, 19, 17], ⟨569, true, (164379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [74, 9, 99, 2, 74], ⟨56, false, (7743/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 82, 29, 48, 109, 54, 97], ⟨237, true, (1878/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 37, 101, 104, 110, 99, 98], ⟨236, true, (116081/1000000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (116081/1000000)⟩, ⟨237, true, (1878/15625)⟩, ⟨56, false, (7743/20000)⟩, ⟨569, true, (164379/1000000)⟩, ⟨156, true, (41201/250000)⟩, ⟨56, true, (142809/1000000)⟩, ⟨378, true, (921/6250)⟩, ⟨689, true, (39683/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [33, 11, 102, 103, 50, 106], ⟨56, true, (72477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [34, 12, 103, 104, 84, 40, 29], ⟨256, false, (398601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [75, 91, 41, 57, 98, 49, 87], ⟨179, true, (62729/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [71, 17, 98, 100, 101, 57], ⟨246, true, (3863/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [72, 18, 99, 101, 61, 98, 56], ⟨346, true, (17963/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [73, 19, 100, 102, 6, 24, 41], ⟨367, true, (158111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [73, 95, 97, 59, 6, 2, 50], ⟨267, true, (118189/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [73, 91, 13, 98, 116, 65, 39], ⟨17, true, (169701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (169701/1000000)⟩, ⟨267, true, (118189/1000000)⟩, ⟨367, true, (158111/1000000)⟩, ⟨346, true, (17963/100000)⟩, ⟨246, true, (3863/31250)⟩, ⟨179, true, (62729/500000)⟩, ⟨256, false, (398601/1000000)⟩, ⟨56, true, (72477/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [74, 92, 14, 99, 54, 85], ⟨78, false, (547249/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [75, 93, 15, 100, 44, 58, 39], ⟨79, true, (46163/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,8, true⟩, [76, 94, 16, 101, 109, 80], ⟨278, false, (526213/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 4,1, false⟩, [77, 95, 17, 102, 105, 75, 62], ⟨147, false, (52637/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 4,8, false⟩, [78, 96, 18, 103, 28, 27], ⟨478, false, (4101/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [79, 97, 19, 104, 105, 35], ⟨157, true, (145297/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,9, false⟩, [80, 98, 20, 105, 62, 35], ⟨579, true, (13373/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [79, 1, 55, 104, 72, 71, 115], ⟨237, true, (5571/40000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (5571/40000)⟩, ⟨579, true, (13373/125000)⟩, ⟨157, true, (145297/1000000)⟩, ⟨478, false, (4101/20000)⟩, ⟨147, false, (52637/200000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨79, true, (46163/250000)⟩, ⟨78, false, (547249/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [80, 2, 56, 105, 45, 114], ⟨247, true, (130379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [81, 3, 57, 106, 37, 45, 44], ⟨278, true, (22227/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [82, 4, 58, 107, 44, 112], ⟨347, true, (24591/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,5, false⟩, [82, 4, 105, 108, 98, 68], ⟨57, false, (24143/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [83, 5, 106, 109, 127, 19, 121], ⟨67, true, (20711/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [84, 6, 107, 110, 114, 46, 66], ⟨378, true, (18519/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [85, 7, 108, 111, 46, 69], ⟨147, true, (46967/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [86, 8, 109, 112, 65, 27, 37], ⟨167, true, (1123/8000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (1123/8000)⟩, ⟨147, true, (46967/500000)⟩, ⟨378, true, (18519/125000)⟩, ⟨67, true, (20711/200000)⟩, ⟨57, false, (24143/62500)⟩, ⟨347, true, (24591/200000)⟩, ⟨278, true, (22227/125000)⟩, ⟨247, true, (130379/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨167, true, (1123/8000)⟩, ⟨147, true, (46967/500000)⟩, ⟨378, true, (18519/125000)⟩, ⟨67, true, (20711/200000)⟩, ⟨57, false, (24143/62500)⟩, ⟨347, true, (24591/200000)⟩, ⟨278, true, (22227/125000)⟩, ⟨247, true, (130379/1000000)⟩, ⟨237, true, (5571/40000)⟩, ⟨579, true, (13373/125000)⟩, ⟨157, true, (145297/1000000)⟩, ⟨478, false, (4101/20000)⟩, ⟨147, false, (52637/200000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨79, true, (46163/250000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨17, true, (169701/1000000)⟩, ⟨267, true, (118189/1000000)⟩, ⟨367, true, (158111/1000000)⟩, ⟨346, true, (17963/100000)⟩, ⟨179, true, (62729/500000)⟩, ⟨256, false, (398601/1000000)⟩, ⟨56, true, (72477/500000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨56, false, (7743/20000)⟩, ⟨569, true, (164379/1000000)⟩, ⟨156, true, (41201/250000)⟩, ⟨689, true, (39683/250000)⟩, ⟨567, true, (114153/1000000)⟩, ⟨456, true, (81773/250000)⟩, ⟨468, true, (152817/1000000)⟩, ⟨568, true, (15843/40000)⟩, ⟨356, true, (59453/250000)⟩, ⟨169, true, (127197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (695399/1000000)⟩, ⟨134, false, (342217/500000)⟩, ⟨158, true, (6014/15625)⟩, ⟨18, true, (3039/10000)⟩, ⟨45, true, (90461/200000)⟩, ⟨39, true, (58763/200000)⟩, ⟨789, true, (75517/500000)⟩, ⟨257, true, (5923/62500)⟩, ⟨189, true, (1301/10000)⟩, ⟨256, true, (120153/1000000)⟩, ⟨38, true, (111339/1000000)⟩, ⟨59, true, (28731/250000)⟩, ⟨57, true, (5147/25000)⟩, ⟨148, true, (16439/125000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 46, 56, 58, 59, 61, 63, 67, 68, 70, 73, 74, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 128, 129, 131, 132, 133, 134, 135] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [53, 9, 75, 78, 48, 37, 43], ⟨178, true, (91097/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [54, 10, 76, 79, 31, 32, 28], ⟨678, true, (203439/1000000)⟩⟩, ⟨.polynomial 81, [87, 64], ⟨149, true, (18417/125000)⟩⟩, ⟨.polynomial 82, [6, 31], ⟨58, true, (362279/500000)⟩⟩, ⟨.polynomial 0, [99, 26, 48], ⟨25, true, (358107/1000000)⟩⟩, ⟨.polynomial 1, [98, 97, 24], ⟨34, true, (36563/100000)⟩⟩, ⟨.polynomial 83, [99, 28, 38], ⟨35, true, (237883/500000)⟩⟩, ⟨.polynomial 84, [100, 10, 25], ⟨37, true, (177333/500000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (177333/500000)⟩, ⟨35, true, (237883/500000)⟩, ⟨34, true, (36563/100000)⟩, ⟨25, true, (358107/1000000)⟩, ⟨58, true, (362279/500000)⟩, ⟨149, true, (18417/125000)⟩, ⟨678, true, (203439/1000000)⟩, ⟨178, true, (91097/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [100, 97, 38], ⟨48, true, (338817/1000000)⟩⟩, ⟨.polynomial 86, [12, 98, 7], ⟨78, true, (199997/500000)⟩⟩, ⟨.polynomial 87, [33, 96, 89], ⟨123, true, (302081/1000000)⟩⟩, ⟨.polynomial 88, [18, 53, 89], ⟨245, true, (318147/1000000)⟩⟩, ⟨.polynomial 89, [56, 98, 38], ⟨125, true, (377957/1000000)⟩⟩, ⟨.polynomial 90, [55, 19, 86], ⟨258, true, (22849/62500)⟩⟩, ⟨.polynomial 91, [100, 31, 14], ⟨127, true, (87891/250000)⟩⟩, ⟨.polynomial 92, [101, 99, 48], ⟨129, true, (313197/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (313197/1000000)⟩, ⟨127, true, (87891/250000)⟩, ⟨258, true, (22849/62500)⟩, ⟨125, true, (377957/1000000)⟩, ⟨245, true, (318147/1000000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨78, true, (199997/500000)⟩, ⟨48, true, (338817/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [21, 96, 94], ⟨345, true, (61791/200000)⟩⟩, ⟨.polynomial 3, [97, 19, 90], ⟨358, true, (41769/125000)⟩⟩, ⟨.polynomial 93, [96, 19, 28], ⟨145, true, (332231/1000000)⟩⟩, ⟨.polynomial 4, [97, 94, 28], ⟨459, true, (36623/125000)⟩⟩, ⟨.polynomial 94, [30, 93, 19], ⟨158, true, (420491/1000000)⟩⟩, ⟨.polynomial 95, [49, 94, 19], ⟨568, true, (12831/31250)⟩⟩, ⟨.polynomial 96, [95, 31, 63], ⟨589, true, (175509/500000)⟩⟩, ⟨.polynomial 5, [119, 19, 18, 68, 93], ⟨28, true, (61259/500000)⟩⟩]
def state17 : List Endpoint := [⟨28, true, (61259/500000)⟩, ⟨589, true, (175509/500000)⟩, ⟨568, true, (12831/31250)⟩, ⟨158, true, (420491/1000000)⟩, ⟨459, true, (36623/125000)⟩, ⟨145, true, (332231/1000000)⟩, ⟨358, true, (41769/125000)⟩, ⟨345, true, (61791/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [20, 114, 70, 62, 89], ⟨15, true, (116761/1000000)⟩⟩, ⟨.polynomial 97, [72, 114, 21, 28, 40], ⟨56, true, (86047/500000)⟩⟩, ⟨.polynomial 10, [15, 108, 114, 109, 81], ⟨234, true, (24933/250000)⟩⟩, ⟨.polynomial 11, [16, 9, 115, 108, 82], ⟨235, true, (205363/1000000)⟩⟩, ⟨.polynomial 11, [17, 10, 116, 109, 92], ⟨138, true, (94299/500000)⟩⟩, ⟨.polynomial 16, [12, 26, 112, 9, 83], ⟨349, true, (309199/1000000)⟩⟩, ⟨.polynomial 98, [13, 105, 0, 108, 83], ⟨347, true, (25117/200000)⟩⟩, ⟨.polynomial 99, [12, 106, 109, 28, 84], ⟨147, true, (97429/1000000)⟩⟩]
def state18 : List Endpoint := [⟨147, true, (97429/1000000)⟩, ⟨347, true, (25117/200000)⟩, ⟨349, true, (309199/1000000)⟩, ⟨138, true, (94299/500000)⟩, ⟨235, true, (205363/1000000)⟩, ⟨234, true, (24933/250000)⟩, ⟨56, true, (86047/500000)⟩, ⟨15, true, (116761/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [25, 105, 28, 112, 88], ⟨57, true, (52967/250000)⟩⟩, ⟨.polynomial 20, [72, 107, 8, 13, 87], ⟨59, true, (67843/500000)⟩⟩, ⟨.polynomial 100, [22, 108, 21, 14, 88], ⟨259, true, (62407/250000)⟩⟩, ⟨.polynomial 23, [18, 109, 116, 15, 89], ⟨359, true, (55909/200000)⟩⟩, ⟨.polynomial 24, [117, 109, 116, 15, 92], ⟨157, true, (7579/50000)⟩⟩, ⟨.polynomial 25, [117, 14, 1, 110, 93], ⟨579, true, (1113/10000)⟩⟩, ⟨.polynomial 101, [27, 35, 22, 121, 100], ⟨139, true, (52027/250000)⟩⟩, ⟨.polynomial 102, [131, 17, 128, 68, 63], ⟨468, true, (44301/250000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (44301/250000)⟩, ⟨139, true, (52027/250000)⟩, ⟨579, true, (1113/10000)⟩, ⟨157, true, (7579/50000)⟩, ⟨359, true, (55909/200000)⟩, ⟨259, true, (62407/250000)⟩, ⟨59, true, (67843/500000)⟩, ⟨57, true, (52967/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨468, true, (44301/250000)⟩, ⟨139, true, (52027/250000)⟩, ⟨579, true, (1113/10000)⟩, ⟨157, true, (7579/50000)⟩, ⟨359, true, (55909/200000)⟩, ⟨259, true, (62407/250000)⟩, ⟨59, true, (67843/500000)⟩, ⟨57, true, (52967/250000)⟩, ⟨147, true, (97429/1000000)⟩, ⟨347, true, (25117/200000)⟩, ⟨349, true, (309199/1000000)⟩, ⟨138, true, (94299/500000)⟩, ⟨235, true, (205363/1000000)⟩, ⟨234, true, (24933/250000)⟩, ⟨56, true, (86047/500000)⟩, ⟨15, true, (116761/1000000)⟩, ⟨28, true, (61259/500000)⟩, ⟨589, true, (175509/500000)⟩, ⟨568, true, (12831/31250)⟩, ⟨158, true, (420491/1000000)⟩, ⟨459, true, (36623/125000)⟩, ⟨145, true, (332231/1000000)⟩, ⟨358, true, (41769/125000)⟩, ⟨345, true, (61791/200000)⟩, ⟨129, true, (313197/1000000)⟩, ⟨127, true, (87891/250000)⟩, ⟨258, true, (22849/62500)⟩, ⟨125, true, (377957/1000000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨78, true, (199997/500000)⟩, ⟨48, true, (338817/1000000)⟩, ⟨37, true, (177333/500000)⟩, ⟨34, true, (36563/100000)⟩, ⟨58, true, (362279/500000)⟩, ⟨67, true, (20711/200000)⟩, ⟨57, false, (24143/62500)⟩, ⟨237, true, (5571/40000)⟩, ⟨478, false, (4101/20000)⟩, ⟨147, false, (52637/200000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨79, true, (46163/250000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨17, true, (169701/1000000)⟩, ⟨179, true, (62729/500000)⟩, ⟨256, false, (398601/1000000)⟩, ⟨236, true, (116081/1000000)⟩, ⟨56, false, (7743/20000)⟩, ⟨569, true, (164379/1000000)⟩, ⟨156, true, (41201/250000)⟩, ⟨456, true, (81773/250000)⟩, ⟨356, true, (59453/250000)⟩, ⟨169, true, (127197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (695399/1000000)⟩, ⟨134, false, (342217/500000)⟩, ⟨45, true, (90461/200000)⟩, ⟨39, true, (58763/200000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨258, false, (16774150043/20000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 43, 44, 48, 51, 52, 53, 54, 55, 56, 60, 61, 63, 64, 65, 66, 69, 72, 73, 74, 75, 76, 79, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [31, 80, 29, 87, 35], ⟨378, true, (90843/500000)⟩⟩, ⟨.polynomial 29, [17, 23, 34, 95, 69], ⟨38, true, (25831/200000)⟩⟩, ⟨.polynomial 104, [83, 103, 26, 16, 7, 99, 71], ⟨69, true, (51597/500000)⟩⟩, ⟨.polynomial 105, [24, 98, 22, 101, 87, 100, 49], ⟨148, true, (50789/250000)⟩⟩, ⟨.polynomial 37, [51, 20, 95, 37, 9, 99, 76], ⟨256, true, (126381/1000000)⟩⟩, ⟨.polynomial 38, [27, 106, 38, 50, 3, 0, 82], ⟨268, true, (150221/1000000)⟩⟩, ⟨.polynomial 39, [39, 97, 23, 107, 12, 0, 78], ⟨256, true, (6871/50000)⟩⟩, ⟨.polynomial 40, [30, 99, 28, 52, 97, 0, 60], ⟨246, true, (91653/500000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (91653/500000)⟩, ⟨256, true, (6871/50000)⟩, ⟨268, true, (150221/1000000)⟩, ⟨256, true, (126381/1000000)⟩, ⟨148, true, (50789/250000)⟩, ⟨69, true, (51597/500000)⟩, ⟨38, true, (25831/200000)⟩, ⟨378, true, (90843/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 106, [27, 53, 19, 1, 30, 100, 61], ⟨268, true, (152149/1000000)⟩⟩, ⟨.polynomial 107, [30, 100, 90, 1, 29, 101, 53], ⟨149, true, (1179/6250)⟩⟩, ⟨.polynomial 107, [31, 101, 91, 2, 30, 102, 70], ⟨256, true, (141759/1000000)⟩⟩, ⟨.polynomial 41, [30, 102, 28, 103, 92, 2, 55], ⟨189, true, (13469/62500)⟩⟩, ⟨.polynomial 108, [105, 16, 2, 24, 36, 35, 65], ⟨249, true, (385739/1000000)⟩⟩, ⟨.polynomial 109, [68, 14, 33, 113, 19, 103, 66], ⟨49, true, (338343/1000000)⟩⟩, ⟨.polynomial 110, [47, 15, 31, 114, 20, 25, 67], ⟨89, true, (12327/31250)⟩⟩, ⟨.polynomial 111, [64, 16, 62, 105, 35, 101, 68], ⟨469, true, (240573/1000000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (240573/1000000)⟩, ⟨89, true, (12327/31250)⟩, ⟨49, true, (338343/1000000)⟩, ⟨249, true, (385739/1000000)⟩, ⟨189, true, (13469/62500)⟩, ⟨256, true, (141759/1000000)⟩, ⟨149, true, (1179/6250)⟩, ⟨268, true, (152149/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [49, 98, 1, 101, 22, 99, 74], ⟨47, true, (85991/500000)⟩⟩, ⟨.polynomial 112, [29, 25, 44, 26, 45, 102, 70], ⟨247, true, (34357/250000)⟩⟩, ⟨.polynomial 113, [45, 100, 99, 0, 42, 103, 56], ⟨259, true, (29279/100000)⟩⟩, ⟨.polynomial 113, [46, 101, 100, 1, 43, 104, 86], ⟨147, true, (3283/31250)⟩⟩, ⟨.polynomial 114, [18, 22, 5, 107, 76, 100, 55], ⟨389, true, (101459/500000)⟩⟩, ⟨.polynomial 52, [34, 24, 114, 108, 49, 106, 75], ⟨257, true, (63827/500000)⟩⟩, ⟨.polynomial 115, [54, 102, 5, 44, 53, 106, 96], ⟨347, true, (35509/250000)⟩⟩, ⟨.polynomial 116, [116, 103, 3, 49, 48, 107, 82], ⟨247, true, (139617/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (139617/1000000)⟩, ⟨347, true, (35509/250000)⟩, ⟨257, true, (63827/500000)⟩, ⟨389, true, (101459/500000)⟩, ⟨147, true, (3283/31250)⟩, ⟨259, true, (29279/100000)⟩, ⟨247, true, (34357/250000)⟩, ⟨47, true, (85991/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [46, 121, 57, 110, 22, 72, 101], ⟨168, true, (68393/500000)⟩⟩, ⟨.polynomial 54, [109, 67, 58, 5, 55, 28, 100], ⟨178, true, (103811/500000)⟩⟩, ⟨.polynomial 117, [107, 17, 50, 44, 7, 1, 95], ⟨689, true, (109973/500000)⟩⟩, ⟨.polynomial 56, [40, 78, 117, 118, 55, 11, 97], ⟨369, true, (72223/500000)⟩⟩, ⟨.polynomial 118, [40, 2, 55, 27, 56, 108, 81], ⟨278, true, (200461/1000000)⟩⟩, ⟨.polynomial 57, [113, 69, 62, 111, 59, 31, 104], ⟨789, true, (88599/500000)⟩⟩, ⟨.polynomial 58, [53, 73, 118, 112, 120, 32, 92], ⟨379, true, (713/3125)⟩⟩, ⟨.polynomial 119, [132, 129, 23], ⟨24, true, (184653/500000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (184653/500000)⟩, ⟨379, true, (713/3125)⟩, ⟨789, true, (88599/500000)⟩, ⟨278, true, (200461/1000000)⟩, ⟨369, true, (72223/500000)⟩, ⟨689, true, (109973/500000)⟩, ⟨178, true, (103811/500000)⟩, ⟨168, true, (68393/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨24, true, (184653/500000)⟩, ⟨379, true, (713/3125)⟩, ⟨789, true, (88599/500000)⟩, ⟨278, true, (200461/1000000)⟩, ⟨369, true, (72223/500000)⟩, ⟨689, true, (109973/500000)⟩, ⟨178, true, (103811/500000)⟩, ⟨168, true, (68393/500000)⟩, ⟨247, true, (139617/1000000)⟩, ⟨347, true, (35509/250000)⟩, ⟨257, true, (63827/500000)⟩, ⟨389, true, (101459/500000)⟩, ⟨147, true, (3283/31250)⟩, ⟨47, true, (85991/500000)⟩, ⟨49, true, (338343/1000000)⟩, ⟨249, true, (385739/1000000)⟩, ⟨189, true, (13469/62500)⟩, ⟨256, true, (141759/1000000)⟩, ⟨149, true, (1179/6250)⟩, ⟨246, true, (91653/500000)⟩, ⟨148, true, (50789/250000)⟩, ⟨69, true, (51597/500000)⟩, ⟨38, true, (25831/200000)⟩, ⟨378, true, (90843/500000)⟩, ⟨468, true, (44301/250000)⟩, ⟨139, true, (52027/250000)⟩, ⟨579, true, (1113/10000)⟩, ⟨157, true, (7579/50000)⟩, ⟨359, true, (55909/200000)⟩, ⟨59, true, (67843/500000)⟩, ⟨57, true, (52967/250000)⟩, ⟨349, true, (309199/1000000)⟩, ⟨235, true, (205363/1000000)⟩, ⟨234, true, (24933/250000)⟩, ⟨56, true, (86047/500000)⟩, ⟨15, true, (116761/1000000)⟩, ⟨129, true, (313197/1000000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨78, true, (199997/500000)⟩, ⟨37, true, (177333/500000)⟩, ⟨34, true, (36563/100000)⟩, ⟨58, true, (362279/500000)⟩, ⟨67, true, (20711/200000)⟩, ⟨237, true, (5571/40000)⟩, ⟨478, false, (4101/20000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨78, false, (547249/1000000)⟩, ⟨356, true, (59453/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35049/40000)⟩, ⟨18, false, (749439/1000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 21, 22, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 42, 44, 45, 46, 47, 56, 60, 61, 63, 64, 65, 66, 68, 69, 71, 73, 82, 84, 89, 90, 91, 93, 94, 95, 96, 97, 98, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 120, [87, 34, 47], ⟨35, true, (251453/500000)⟩⟩, ⟨.polynomial 59, [88, 22, 5], ⟨39, true, (2129/6250)⟩⟩, ⟨.polynomial 60, [15, 32, 75], ⟨45, true, (9537/20000)⟩⟩, ⟨.polynomial 61, [89, 86, 27], ⟨48, true, (90801/250000)⟩⟩, ⟨.polynomial 121, [17, 50, 48], ⟨48, false, (580317/1000000)⟩⟩, ⟨.polynomial 122, [39, 67, 88], ⟨568, false, (611131/1000000)⟩⟩, ⟨.polynomial 63, [91, 89, 13], ⟨18, true, (161393/500000)⟩⟩, ⟨.polynomial 65, [90, 28, 12], ⟨89, true, (20807/50000)⟩⟩]
def state24 : List Endpoint := [⟨89, true, (20807/50000)⟩, ⟨18, true, (161393/500000)⟩, ⟨568, false, (611131/1000000)⟩, ⟨48, false, (580317/1000000)⟩, ⟨48, true, (90801/250000)⟩, ⟨45, true, (9537/20000)⟩, ⟨39, true, (2129/6250)⟩, ⟨35, true, (251453/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [16, 18, 81], ⟨245, true, (360271/1000000)⟩⟩, ⟨.polynomial 67, [19, 12, 77], ⟨258, true, (84223/200000)⟩⟩, ⟨.polynomial 69, [19, 85, 83], ⟨345, true, (82009/250000)⟩⟩, ⟨.polynomial 70, [86, 34, 79], ⟨358, true, (183843/500000)⟩⟩, ⟨.polynomial 71, [85, 24, 39], ⟨145, true, (87409/250000)⟩⟩, ⟨.polynomial 72, [86, 83, 39], ⟨459, true, (2973/10000)⟩⟩, ⟨.polynomial 73, [41, 82, 20], ⟨158, true, (226101/500000)⟩⟩, ⟨.polynomial 74, [83, 41, 17], ⟨589, true, (190749/500000)⟩⟩]
def state25 : List Endpoint := [⟨589, true, (190749/500000)⟩, ⟨158, true, (226101/500000)⟩, ⟨459, true, (2973/10000)⟩, ⟨145, true, (87409/250000)⟩, ⟨358, true, (183843/500000)⟩, ⟨345, true, (82009/250000)⟩, ⟨258, true, (84223/200000)⟩, ⟨245, true, (360271/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 123, [16, 11], ⟨28, true, (159809/1000000)⟩⟩, ⟨.polynomial 124, [5, 11], ⟨368, true, (148033/1000000)⟩⟩, ⟨.polynomial 77, [5], ⟨134, false, (162591/250000)⟩⟩, ⟨.polynomial 78, [8], ⟨135, false, (167991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [87, 37, 54, 109, 104, 56, 89], ⟨169, true, (147919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 100, 42, 110, 20, 53, 49], ⟨356, true, (267831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 101, 43, 111, 61, 65, 23], ⟨367, true, (23801/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [89, 102, 44, 112, 53, 33, 49], ⟨567, true, (21/160)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (21/160)⟩, ⟨367, true, (23801/125000)⟩, ⟨356, true, (267831/1000000)⟩, ⟨169, true, (147919/1000000)⟩, ⟨135, false, (167991/250000)⟩, ⟨134, false, (162591/250000)⟩, ⟨368, true, (148033/1000000)⟩, ⟨28, true, (159809/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 103, 45, 113, 65, 14, 8], ⟨568, true, (55817/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [91, 104, 46, 114, 63, 28, 27], ⟨678, true, (6843/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 100, 111, 113, 23, 15, 13], ⟨456, true, (5503/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [91, 101, 112, 114, 19, 38, 43], ⟨689, true, (117463/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [23, 52, 111, 114, 25, 69], ⟨56, true, (96267/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [24, 53, 112, 115, 43, 21], ⟨69, true, (120911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [25, 54, 113, 116, 65, 17, 15], ⟨156, true, (207837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [26, 55, 114, 117, 93, 103], ⟨568, false, (580479/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, false, (580479/1000000)⟩, ⟨156, true, (207837/1000000)⟩, ⟨69, true, (120911/1000000)⟩, ⟨56, true, (96267/500000)⟩, ⟨689, true, (117463/500000)⟩, ⟨456, true, (5503/15625)⟩, ⟨678, true, (6843/31250)⟩, ⟨568, true, (55817/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [27, 56, 115, 118, 61, 18, 16], ⟨569, true, (100489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [95, 8, 116, 4, 95], ⟨56, false, (336689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [96, 9, 117, 5, 30, 106], ⟨468, true, (48741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [96, 42, 118, 120, 125, 72, 117], ⟨236, true, (23789/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [82, 10, 119, 78, 103, 46, 26], ⟨256, false, (340793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [83, 11, 120, 79, 102, 112, 25], ⟨356, false, (237807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, true⟩, [84, 12, 121, 80, 98, 40], ⟨689, false, (531399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [98, 112, 49, 47, 75, 57, 108], ⟨179, true, (35093/250000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (35093/250000)⟩, ⟨689, false, (531399/1000000)⟩, ⟨356, false, (237807/500000)⟩, ⟨256, false, (340793/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨468, true, (48741/250000)⟩, ⟨56, false, (336689/1000000)⟩, ⟨569, true, (100489/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨179, true, (35093/250000)⟩, ⟨689, false, (531399/1000000)⟩, ⟨356, false, (237807/500000)⟩, ⟨256, false, (340793/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨468, true, (48741/250000)⟩, ⟨56, false, (336689/1000000)⟩, ⟨569, true, (100489/500000)⟩, ⟨568, false, (580479/1000000)⟩, ⟨156, true, (207837/1000000)⟩, ⟨69, true, (120911/1000000)⟩, ⟨56, true, (96267/500000)⟩, ⟨689, true, (117463/500000)⟩, ⟨456, true, (5503/15625)⟩, ⟨568, true, (55817/125000)⟩, ⟨567, true, (21/160)⟩, ⟨367, true, (23801/125000)⟩, ⟨356, true, (267831/1000000)⟩, ⟨169, true, (147919/1000000)⟩, ⟨135, false, (167991/250000)⟩, ⟨134, false, (162591/250000)⟩, ⟨368, true, (148033/1000000)⟩, ⟨28, true, (159809/1000000)⟩, ⟨589, true, (190749/500000)⟩, ⟨158, true, (226101/500000)⟩, ⟨145, true, (87409/250000)⟩, ⟨358, true, (183843/500000)⟩, ⟨345, true, (82009/250000)⟩, ⟨245, true, (360271/1000000)⟩, ⟨89, true, (20807/50000)⟩, ⟨18, true, (161393/500000)⟩, ⟨48, true, (90801/250000)⟩, ⟨39, true, (2129/6250)⟩, ⟨35, true, (251453/500000)⟩, ⟨789, true, (88599/500000)⟩, ⟨168, true, (68393/500000)⟩, ⟨347, true, (35509/250000)⟩, ⟨257, true, (63827/500000)⟩, ⟨47, true, (85991/500000)⟩, ⟨249, true, (385739/1000000)⟩, ⟨189, true, (13469/62500)⟩, ⟨256, true, (141759/1000000)⟩, ⟨149, true, (1179/6250)⟩, ⟨246, true, (91653/500000)⟩, ⟨148, true, (50789/250000)⟩, ⟨38, true, (25831/200000)⟩, ⟨378, true, (90843/500000)⟩, ⟨139, true, (52027/250000)⟩, ⟨359, true, (55909/200000)⟩, ⟨59, true, (67843/500000)⟩, ⟨349, true, (309199/1000000)⟩, ⟨234, true, (24933/250000)⟩, ⟨15, true, (116761/1000000)⟩, ⟨34, true, (36563/100000)⟩, ⟨58, true, (362279/500000)⟩, ⟨478, false, (4101/20000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨345, false, (140352455953/250000000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 36, 38, 39, 42, 47, 49, 50, 53, 55, 56, 57, 58, 59, 60, 62, 63, 65, 68, 69, 71, 73, 75, 80, 81, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 18, 85, 86, 51, 84, 50], ⟨346, true, (23649/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 80, 82, 37, 5, 44, 42], ⟨267, true, (67689/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,4, true⟩, [66, 76, 48, 83, 55, 72, 33], ⟨47, false, (79443/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [67, 77, 49, 84, 36, 57], ⟨57, true, (108329/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [68, 78, 50, 85, 97, 56, 34], ⟨17, true, (181763/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [69, 79, 51, 86, 50, 74], ⟨78, false, (108821/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [70, 80, 52, 87, 38, 55, 35], ⟨79, true, (44273/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [71, 81, 53, 88, 89, 31], ⟨157, true, (157177/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (157177/1000000)⟩, ⟨79, true, (44273/200000)⟩, ⟨78, false, (108821/200000)⟩, ⟨17, true, (181763/1000000)⟩, ⟨57, true, (108329/500000)⟩, ⟨47, false, (79443/250000)⟩, ⟨267, true, (67689/500000)⟩, ⟨346, true, (23649/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,9, false⟩, [72, 82, 54, 89, 56, 31], ⟨579, true, (2917/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [70, 0, 85, 88, 100, 20, 19], ⟨67, true, (29723/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [71, 1, 86, 89, 41, 64, 39], ⟨78, true, (111843/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [72, 2, 87, 90, 39, 50], ⟨247, true, (151561/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [73, 3, 88, 91, 96, 94, 59], ⟨137, true, (156717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [74, 4, 89, 92, 38, 55], ⟨147, true, (109357/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [75, 5, 90, 93, 58, 38, 54], ⟨178, true, (256261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [76, 6, 91, 94, 20, 29, 27], ⟨678, true, (15887/62500)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (15887/62500)⟩, ⟨178, true, (256261/1000000)⟩, ⟨147, true, (109357/1000000)⟩, ⟨137, true, (156717/500000)⟩, ⟨247, true, (151561/1000000)⟩, ⟨78, true, (111843/250000)⟩, ⟨67, true, (29723/250000)⟩, ⟨579, true, (2917/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,8, false⟩, [24, 0, 90, 31, 42, 37], ⟨378, true, (92363/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,9, false⟩, [25, 1, 91, 32, 24, 40], ⟨579, true, (59229/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,8, true⟩, [26, 2, 92, 33, 78, 53], ⟨178, false, (484717/1000000)⟩⟩, ⟨.polynomial 125, [113, 9, 17], ⟨27, true, (34727/100000)⟩⟩, ⟨.polynomial 1, [112, 111, 19], ⟨34, true, (46899/125000)⟩⟩, ⟨.polynomial 83, [113, 32, 38], ⟨35, true, (110673/200000)⟩⟩, ⟨.polynomial 84, [114, 12, 38], ⟨37, true, (4023/10000)⟩⟩, ⟨.polynomial 126, [61, 19, 102], ⟨45, true, (12041/25000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (12041/25000)⟩, ⟨37, true, (4023/10000)⟩, ⟨35, true, (110673/200000)⟩, ⟨34, true, (46899/125000)⟩, ⟨27, true, (34727/100000)⟩, ⟨178, false, (484717/1000000)⟩, ⟨579, true, (59229/500000)⟩, ⟨378, true, (92363/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨45, true, (12041/25000)⟩, ⟨37, true, (4023/10000)⟩, ⟨35, true, (110673/200000)⟩, ⟨34, true, (46899/125000)⟩, ⟨27, true, (34727/100000)⟩, ⟨178, false, (484717/1000000)⟩, ⟨579, true, (59229/500000)⟩, ⟨378, true, (92363/500000)⟩, ⟨678, true, (15887/62500)⟩, ⟨178, true, (256261/1000000)⟩, ⟨147, true, (109357/1000000)⟩, ⟨137, true, (156717/500000)⟩, ⟨247, true, (151561/1000000)⟩, ⟨78, true, (111843/250000)⟩, ⟨67, true, (29723/250000)⟩, ⟨157, true, (157177/1000000)⟩, ⟨79, true, (44273/200000)⟩, ⟨78, false, (108821/200000)⟩, ⟨17, true, (181763/1000000)⟩, ⟨57, true, (108329/500000)⟩, ⟨47, false, (79443/250000)⟩, ⟨179, true, (35093/250000)⟩, ⟨689, false, (531399/1000000)⟩, ⟨356, false, (237807/500000)⟩, ⟨256, false, (340793/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨468, true, (48741/250000)⟩, ⟨56, false, (336689/1000000)⟩, ⟨569, true, (100489/500000)⟩, ⟨568, false, (580479/1000000)⟩, ⟨156, true, (207837/1000000)⟩, ⟨69, true, (120911/1000000)⟩, ⟨689, true, (117463/500000)⟩, ⟨456, true, (5503/15625)⟩, ⟨567, true, (21/160)⟩, ⟨367, true, (23801/125000)⟩, ⟨356, true, (267831/1000000)⟩, ⟨169, true, (147919/1000000)⟩, ⟨135, false, (167991/250000)⟩, ⟨134, false, (162591/250000)⟩, ⟨368, true, (148033/1000000)⟩, ⟨28, true, (159809/1000000)⟩, ⟨345, true, (82009/250000)⟩, ⟨18, true, (161393/500000)⟩, ⟨789, true, (88599/500000)⟩, ⟨257, true, (63827/500000)⟩, ⟨256, true, (141759/1000000)⟩, ⟨59, true, (67843/500000)⟩, ⟨478, false, (4101/20000)⟩, ⟨278, false, (526213/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨378, false, (68177/200000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (65860528901/125000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 51, 54, 58, 61, 65, 73, 79, 80, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 85, [81, 79, 26], ⟨48, true, (95241/250000)⟩⟩, ⟨.polynomial 127, [20, 14, 65], ⟨58, true, (75703/100000)⟩⟩, ⟨.polynomial 127, [61, 15, 66], ⟨57, false, (335853/1000000)⟩⟩, ⟨.polynomial 86, [17, 82, 11], ⟨78, true, (116521/250000)⟩⟩, ⟨.polynomial 86, [21, 18, 83], ⟨678, false, (332213/1000000)⟩⟩, ⟨.polynomial 128, [84, 36, 37], ⟨89, true, (448837/1000000)⟩⟩, ⟨.polynomial 87, [31, 82, 76], ⟨123, true, (60989/200000)⟩⟩, ⟨.polynomial 88, [19, 52, 76], ⟨245, true, (74443/200000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (74443/200000)⟩, ⟨123, true, (60989/200000)⟩, ⟨89, true, (448837/1000000)⟩, ⟨678, false, (332213/1000000)⟩, ⟨78, true, (116521/250000)⟩, ⟨57, false, (335853/1000000)⟩, ⟨58, true, (75703/100000)⟩, ⟨48, true, (95241/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [54, 84, 38], ⟨125, true, (110649/250000)⟩⟩, ⟨.polynomial 92, [85, 84, 46], ⟨129, true, (333919/1000000)⟩⟩, ⟨.polynomial 3, [81, 17, 74], ⟨358, true, (185363/500000)⟩⟩, ⟨.polynomial 93, [80, 21, 26], ⟨145, true, (179767/500000)⟩⟩, ⟨.polynomial 4, [81, 78, 18], ⟨459, true, (152229/500000)⟩⟩, ⟨.polynomial 94, [28, 77, 22], ⟨158, true, (253219/500000)⟩⟩, ⟨.polynomial 95, [48, 78, 22], ⟨568, true, (239221/500000)⟩⟩, ⟨.polynomial 96, [79, 21, 59], ⟨589, true, (24291/62500)⟩⟩]
def state33 : List Endpoint := [⟨589, true, (24291/62500)⟩, ⟨568, true, (239221/500000)⟩, ⟨158, true, (253219/500000)⟩, ⟨459, true, (152229/500000)⟩, ⟨145, true, (179767/500000)⟩, ⟨358, true, (185363/500000)⟩, ⟨129, true, (333919/1000000)⟩, ⟨125, true, (110649/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 129, [20, 95, 57, 30, 33], ⟨26, true, (23569/250000)⟩⟩, ⟨.polynomial 8, [15, 97, 64, 60, 75], ⟨15, true, (130333/1000000)⟩⟩, ⟨.polynomial 130, [36, 97, 61, 32, 35], ⟨16, true, (101599/1000000)⟩⟩, ⟨.polynomial 131, [33, 13, 98, 35, 36], ⟨69, true, (135911/1000000)⟩⟩, ⟨.polynomial 10, [13, 93, 98, 94, 75], ⟨234, true, (50059/500000)⟩⟩, ⟨.polynomial 11, [14, 10, 99, 93, 76], ⟨235, true, (222913/1000000)⟩⟩, ⟨.polynomial 132, [24, 9, 69, 64, 82], ⟨359, true, (12347/40000)⟩⟩, ⟨.polynomial 20, [23, 88, 5, 10, 77], ⟨59, true, (75137/500000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (75137/500000)⟩, ⟨359, true, (12347/40000)⟩, ⟨235, true, (222913/1000000)⟩, ⟨234, true, (50059/500000)⟩, ⟨69, true, (135911/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨15, true, (130333/1000000)⟩, ⟨26, true, (23569/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 100, [16, 89, 15, 11, 78], ⟨259, true, (301297/1000000)⟩⟩, ⟨.polynomial 24, [97, 89, 96, 11, 81], ⟨157, true, (667/4000)⟩⟩, ⟨.polynomial 133, [40, 66, 105, 61, 21], ⟨36, true, (2657/25000)⟩⟩, ⟨.polynomial 102, [108, 12, 106, 60, 54], ⟨468, true, (229437/1000000)⟩⟩, ⟨.polynomial 134, [98, 13, 68, 58, 51], ⟨168, true, (158241/1000000)⟩⟩, ⟨.polynomial 103, [30, 93, 25, 100, 80], ⟨57, true, (236911/1000000)⟩⟩, ⟨.polynomial 103, [31, 94, 26, 101, 27], ⟨378, true, (240461/1000000)⟩⟩, ⟨.polynomial 28, [1, 97, 47, 100, 51], ⟨579, true, (3353/25000)⟩⟩]
def state35 : List Endpoint := [⟨579, true, (3353/25000)⟩, ⟨378, true, (240461/1000000)⟩, ⟨57, true, (236911/1000000)⟩, ⟨168, true, (158241/1000000)⟩, ⟨468, true, (229437/1000000)⟩, ⟨36, true, (2657/25000)⟩, ⟨157, true, (667/4000)⟩, ⟨259, true, (301297/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 135, [28, 98, 48, 99, 52], ⟨789, true, (20119/100000)⟩⟩, ⟨.polynomial 136, [74, 2, 29, 111, 82], ⟨38, true, (777/5000)⟩⟩, ⟨.polynomial 137, [23, 5, 74, 20, 63], ⟨138, true, (57553/250000)⟩⟩, ⟨.polynomial 138, [75, 2, 4, 67, 30], ⟨389, true, (64923/250000)⟩⟩, ⟨.polynomial 37, [64, 77, 111, 34, 11, 115, 94], ⟨256, true, (74491/500000)⟩⟩, ⟨.polynomial 139, [79, 116, 70, 3, 73, 36, 96], ⟨346, true, (8549/40000)⟩⟩, ⟨.polynomial 38, [27, 21, 36, 63, 4, 1, 100], ⟨268, true, (16923/100000)⟩⟩, ⟨.polynomial 39, [37, 114, 23, 22, 15, 0, 97], ⟨256, true, (151189/1000000)⟩⟩]
def state36 : List Endpoint := [⟨256, true, (151189/1000000)⟩, ⟨268, true, (16923/100000)⟩, ⟨346, true, (8549/40000)⟩, ⟨256, true, (74491/500000)⟩, ⟨389, true, (64923/250000)⟩, ⟨138, true, (57553/250000)⟩, ⟨38, true, (777/5000)⟩, ⟨789, true, (20119/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨256, true, (151189/1000000)⟩, ⟨346, true, (8549/40000)⟩, ⟨389, true, (64923/250000)⟩, ⟨138, true, (57553/250000)⟩, ⟨38, true, (777/5000)⟩, ⟨789, true, (20119/100000)⟩, ⟨579, true, (3353/25000)⟩, ⟨378, true, (240461/1000000)⟩, ⟨57, true, (236911/1000000)⟩, ⟨468, true, (229437/1000000)⟩, ⟨36, true, (2657/25000)⟩, ⟨157, true, (667/4000)⟩, ⟨259, true, (301297/1000000)⟩, ⟨59, true, (75137/500000)⟩, ⟨359, true, (12347/40000)⟩, ⟨235, true, (222913/1000000)⟩, ⟨234, true, (50059/500000)⟩, ⟨69, true, (135911/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨26, true, (23569/250000)⟩, ⟨589, true, (24291/62500)⟩, ⟨568, true, (239221/500000)⟩, ⟨158, true, (253219/500000)⟩, ⟨459, true, (152229/500000)⟩, ⟨145, true, (179767/500000)⟩, ⟨358, true, (185363/500000)⟩, ⟨129, true, (333919/1000000)⟩, ⟨125, true, (110649/250000)⟩, ⟨245, true, (74443/200000)⟩, ⟨123, true, (60989/200000)⟩, ⟨678, false, (332213/1000000)⟩, ⟨78, true, (116521/250000)⟩, ⟨57, false, (335853/1000000)⟩, ⟨58, true, (75703/100000)⟩, ⟨48, true, (95241/250000)⟩, ⟨37, true, (4023/10000)⟩, ⟨35, true, (110673/200000)⟩, ⟨34, true, (46899/125000)⟩, ⟨178, false, (484717/1000000)⟩, ⟨178, true, (256261/1000000)⟩, ⟨137, true, (156717/500000)⟩, ⟨67, true, (29723/250000)⟩, ⟨78, false, (108821/200000)⟩, ⟨179, true, (35093/250000)⟩, ⟨689, false, (531399/1000000)⟩, ⟨256, false, (340793/1000000)⟩, ⟨236, true, (23789/200000)⟩, ⟨569, true, (100489/500000)⟩, ⟨156, true, (207837/1000000)⟩, ⟨135, false, (167991/250000)⟩, ⟨134, false, (162591/250000)⟩, ⟨345, true, (82009/250000)⟩, ⟨478, false, (4101/20000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨124, false, (54553012523/62500000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩]
theorem retainChecked37 : references state36 [0, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 45, 49, 51, 54, 57, 61, 62, 64, 65, 68, 70, 78, 79, 82, 88, 90, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [51, 73, 24, 46, 71, 0, 49], ⟨246, true, (5189/25000)⟩⟩, ⟨.polynomial 106, [23, 47, 4, 1, 26, 74, 50], ⟨268, true, (771/4000)⟩⟩, ⟨.polynomial 140, [72, 74, 65, 48, 16, 75, 47], ⟨139, true, (29537/125000)⟩⟩, ⟨.polynomial 107, [27, 75, 66, 2, 26, 76, 48], ⟨149, true, (2973/12500)⟩⟩, ⟨.polynomial 41, [26, 76, 24, 77, 67, 2, 49], ⟨189, true, (9277/31250)⟩⟩, ⟨.polynomial 110, [38, 2, 25, 83, 18, 8, 54], ⟨89, true, (239531/500000)⟩⟩, ⟨.polynomial 141, [47, 9, 37, 74, 81, 46, 36], ⟨13, true, (150303/500000)⟩⟩, ⟨.polynomial 142, [35, 4, 30, 36, 19, 78, 56], ⟨249, true, (465389/1000000)⟩⟩]
def state37 : List Endpoint := [⟨249, true, (465389/1000000)⟩, ⟨13, true, (150303/500000)⟩, ⟨89, true, (239531/500000)⟩, ⟨189, true, (9277/31250)⟩, ⟨149, true, (2973/12500)⟩, ⟨139, true, (29537/125000)⟩, ⟨268, true, (771/4000)⟩, ⟨246, true, (5189/25000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 143, [29, 5, 28, 76, 55, 11, 57], ⟨689, true, (36361/125000)⟩⟩, ⟨.polynomial 144, [5, 55, 35, 10, 1, 77, 65], ⟨369, true, (2047/12500)⟩⟩, ⟨.polynomial 145, [30, 45, 4, 79, 23, 17, 67], ⟨379, true, (4227/15625)⟩⟩, ⟨.polynomial 146, [52, 13, 42, 1, 86, 0, 41], ⟨39, true, (19921/50000)⟩⟩, ⟨.polynomial 49, [45, 76, 6, 79, 25, 77, 66], ⟨47, true, (47507/250000)⟩⟩, ⟨.polynomial 147, [35, 77, 8, 80, 76, 78, 67], ⟨147, true, (24571/200000)⟩⟩, ⟨.polynomial 114, [18, 20, 8, 83, 2, 76, 46], ⟨389, true, (152519/500000)⟩⟩, ⟨.polynomial 52, [31, 26, 89, 84, 44, 82, 65], ⟨257, true, (17147/125000)⟩⟩]
def state38 : List Endpoint := [⟨257, true, (17147/125000)⟩, ⟨389, true, (152519/500000)⟩, ⟨147, true, (24571/200000)⟩, ⟨47, true, (47507/250000)⟩, ⟨39, true, (19921/50000)⟩, ⟨379, true, (4227/15625)⟩, ⟨369, true, (2047/12500)⟩, ⟨689, true, (36361/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨257, true, (17147/125000)⟩, ⟨389, true, (152519/500000)⟩, ⟨147, true, (24571/200000)⟩, ⟨47, true, (47507/250000)⟩, ⟨379, true, (4227/15625)⟩, ⟨689, true, (36361/125000)⟩, ⟨13, true, (150303/500000)⟩, ⟨189, true, (9277/31250)⟩, ⟨38, true, (777/5000)⟩, ⟨789, true, (20119/100000)⟩, ⟨579, true, (3353/25000)⟩, ⟨378, true, (240461/1000000)⟩, ⟨57, true, (236911/1000000)⟩, ⟨468, true, (229437/1000000)⟩, ⟨36, true, (2657/25000)⟩, ⟨59, true, (75137/500000)⟩, ⟨235, true, (222913/1000000)⟩, ⟨69, true, (135911/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨26, true, (23569/250000)⟩, ⟨568, true, (239221/500000)⟩, ⟨358, true, (185363/500000)⟩, ⟨125, true, (110649/250000)⟩, ⟨123, true, (60989/200000)⟩, ⟨78, true, (116521/250000)⟩, ⟨58, true, (75703/100000)⟩, ⟨48, true, (95241/250000)⟩, ⟨37, true, (4023/10000)⟩, ⟨35, true, (110673/200000)⟩, ⟨34, true, (46899/125000)⟩, ⟨178, false, (484717/1000000)⟩, ⟨178, true, (256261/1000000)⟩, ⟨78, false, (108821/200000)⟩, ⟨179, true, (35093/250000)⟩, ⟨689, false, (531399/1000000)⟩, ⟨156, true, (207837/1000000)⟩, ⟨135, false, (167991/250000)⟩, ⟨478, false, (4101/20000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 5, 7, 9, 11, 20, 21, 22, 23, 24, 25, 26, 29, 31, 33, 34, 35, 37, 41, 43, 45, 47, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 64, 65, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 88, 91, 92, 93] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 115, [29, 45, 3, 21, 27, 48, 40], ⟨347, true, (4073/25000)⟩⟩, ⟨.polynomial 53, [22, 19, 26, 51, 9, 36, 44], ⟨168, true, (80171/500000)⟩⟩, ⟨.polynomial 148, [48, 54, 55, 22, 17, 0, 36], ⟨15, true, (2907/20000)⟩⟩, ⟨.polynomial 149, [0, 12, 49, 27, 56, 48, 33], ⟨59, true, (83799/500000)⟩⟩, ⟨.polynomial 118, [20, 35, 26, 15, 27, 49, 40], ⟨278, true, (71399/250000)⟩⟩, ⟨.polynomial 150, [33, 38, 2, 9, 11, 15, 41], ⟨79, true, (3658/15625)⟩⟩, ⟨.polynomial 57, [54, 0, 31, 53, 32, 16, 47], ⟨789, true, (207639/1000000)⟩⟩, ⟨.polynomial 60, [10, 19, 56], ⟨45, true, (519939/1000000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (519939/1000000)⟩, ⟨789, true, (207639/1000000)⟩, ⟨79, true, (3658/15625)⟩, ⟨278, true, (71399/250000)⟩, ⟨59, true, (83799/500000)⟩, ⟨15, true, (2907/20000)⟩, ⟨168, true, (80171/500000)⟩, ⟨347, true, (4073/25000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [62, 60, 21], ⟨48, true, (415437/1000000)⟩⟩, ⟨.polynomial 121, [12, 41, 46], ⟨48, false, (559127/1000000)⟩⟩, ⟨.polynomial 62, [22, 34, 55], ⟨58, true, (159199/200000)⟩⟩, ⟨.polynomial 65, [63, 28, 16], ⟨89, true, (519799/1000000)⟩⟩, ⟨.polynomial 67, [12, 7, 57], ⟨258, true, (128943/250000)⟩⟩, ⟨.polynomial 72, [62, 60, 23], ⟨459, true, (8003/25000)⟩⟩, ⟨.polynomial 74, [59, 24, 7], ⟨589, true, (434759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 66, 32, 34, 27, 15, 25], ⟨567, true, (9509/62500)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (9509/62500)⟩, ⟨589, true, (434759/1000000)⟩, ⟨459, true, (8003/25000)⟩, ⟨258, true, (128943/250000)⟩, ⟨89, true, (519799/1000000)⟩, ⟨58, true, (159199/200000)⟩, ⟨48, false, (559127/1000000)⟩, ⟨48, true, (415437/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨567, true, (9509/62500)⟩, ⟨589, true, (434759/1000000)⟩, ⟨459, true, (8003/25000)⟩, ⟨258, true, (128943/250000)⟩, ⟨89, true, (519799/1000000)⟩, ⟨58, true, (159199/200000)⟩, ⟨48, false, (559127/1000000)⟩, ⟨48, true, (415437/1000000)⟩, ⟨45, true, (519939/1000000)⟩, ⟨59, true, (83799/500000)⟩, ⟨347, true, (4073/25000)⟩, ⟨389, true, (152519/500000)⟩, ⟨147, true, (24571/200000)⟩, ⟨47, true, (47507/250000)⟩, ⟨189, true, (9277/31250)⟩, ⟨468, true, (229437/1000000)⟩, ⟨36, true, (2657/25000)⟩, ⟨69, true, (135911/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨26, true, (23569/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 17, 18, 19, 23, 29, 30, 33, 34, 35, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 70] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [25, 31, 17, 19, 5, 3, 1], ⟨568, true, (3221/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [25, 31, 19, 17, 14, 11, 13], ⟨467, true, (138581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [26, 32, 20, 18, 6, 13, 16], ⟨689, true, (329731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [9, 18, 35, 36, 11, 8], ⟨56, true, (684/3125)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [10, 19, 36, 37, 27, 24], ⟨456, false, (12547/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [11, 20, 37, 38, 14, 7, 6], ⟨569, true, (59351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [28, 5, 38, 2, 13, 34], ⟨468, true, (254213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [29, 6, 39, 3, 29], ⟨568, false, (112869/200000)⟩⟩]
def state41 : List Endpoint := [⟨568, false, (112869/200000)⟩, ⟨468, true, (254213/1000000)⟩, ⟨569, true, (59351/250000)⟩, ⟨456, false, (12547/25000)⟩, ⟨56, true, (684/3125)⟩, ⟨689, true, (329731/1000000)⟩, ⟨467, true, (138581/1000000)⟩, ⟨568, true, (3221/6250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [3, 8, 6, 37, 10, 2], ⟨579, true, (28207/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [30, 0, 36, 38, 2, 8, 6], ⟨678, true, (32261/100000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (32261/100000)⟩, ⟨579, true, (28207/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9)))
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hy0 := hstate42 (⟨568, false, (112869/200000)⟩) (by decide +kernel)
  change areaVars W (areaIndex (5,6,8)) ≤ (((112869/200000):ℚ):ℝ) at hy0
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hy0
  have hy1 := hstate42 (⟨678, true, (32261/100000)⟩) (by decide +kernel)
  change (((32261/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at hy1
  rw [← signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)] at hy1
  have hy2 := hstate42 (⟨578, true, (93/1000)⟩) (by decide +kernel)
  change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at hy2
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hy2
  have hy3 := hstate42 (⟨567, true, (9509/62500)⟩) (by decide +kernel)
  change (((9509/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at hy3
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hy3
  norm_num [sgArea,Bracket.eval,sarea] at hy0  hy1  hy2  hy3
  nlinarith only [hy0, hy1, hy2, hy3]


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmmpp
