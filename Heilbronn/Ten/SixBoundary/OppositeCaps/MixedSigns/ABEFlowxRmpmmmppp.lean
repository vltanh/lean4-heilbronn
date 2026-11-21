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

/-! The scalar contradiction of the AB/EF route Rmpmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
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
  exact ht22

def seeds : List Endpoint := [⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨149, false, (911663369/1718750000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨135, false, (437709/500000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨249, false, (434169481491/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (32670484567/250000000000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (733493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((733493/1000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,6,9⟩
def clause : Clause := [[(1,[45, 569]), (-1,[56, 459]), (-1,[59, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,2,5,1,9⟩
def clause : Clause := [[(-1,[258, 189]), (-1,[128, 589]), (1,[289, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (1,[45, 379]), (-1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [[(1,[35, 468]), (-1,[356, 48]), (-1,[56, 348]), (-1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 5 6 8 9
def clause : Clause := [[(-1,[568, 479]), (-1,[689, 457]), (1,[589, 467]), (-1,[569, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨0,2,3,7,8⟩
def clause : Clause := [[(-1,[23, 78]), (-1,[27, 38]), (1,[28, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 6 1 7 8 9
def clause : Clause := [[(1,[178, 69]), (-1,[789, 16]), (-1,[189, 67]), (-1,[179, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 1 6 0 3 7 8
def clause : Clause := [[(1,[37, 168]), (-1,[378, 16]), (-1,[78, 136]), (-1,[38, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (-1,[378, 689]), (1,[389, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C146

namespace C147
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 3 1 0 7 8 9
def clause : Clause := [[(-1,[78, 139]), (-1,[789, 13]), (1,[89, 137]), (-1,[79, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 7 5 1 8 9
def clause : Clause := [[(-1,[158, 479]), (-1,[189, 457]), (1,[589, 147]), (-1,[159, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(1,[37, 678]), (-1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    signed_clause hs C146.terms (by
      have h := p.upper_area.2
      norm_num [C146.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    signed_clause hs C163.terms (by
      have h := p.upper_area.1
      norm_num [C163.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 73, 48], ⟨34, true, (316681/1000000)⟩⟩, ⟨.polynomial 1, [84, 72, 83, 76, 23], ⟨28, true, (51683/500000)⟩⟩, ⟨.polynomial 2, [80, 68, 79, 72, 22], ⟨15, true, (53971/500000)⟩⟩, ⟨.polynomial 3, [77, 70, 75, 0, 20], ⟨14, true, (61603/500000)⟩⟩, ⟨.polynomial 4, [78, 68, 77, 75, 22], ⟨56, true, (121219/1000000)⟩⟩, ⟨.polynomial 5, [88, 48, 83, 64, 19], ⟨38, true, (48707/500000)⟩⟩, ⟨.polynomial 6, [67, 53, 65, 55, 21], ⟨138, true, (50981/500000)⟩⟩, ⟨.polynomial 7, [3, 44, 79, 47, 26], ⟨148, true, (129419/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (129419/1000000)⟩, ⟨138, true, (50981/500000)⟩, ⟨38, true, (48707/500000)⟩, ⟨56, true, (121219/1000000)⟩, ⟨14, true, (61603/500000)⟩, ⟨15, true, (53971/500000)⟩, ⟨28, true, (51683/500000)⟩, ⟨34, true, (316681/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 43, 65, 46, 12], ⟨247, true, (124717/1000000)⟩⟩, ⟨.polynomial 9, [67, 43, 66, 45, 13], ⟨249, true, (56367/200000)⟩⟩, ⟨.polynomial 10, [60, 44, 59, 46, 14], ⟨349, true, (237939/1000000)⟩⟩, ⟨.polynomial 11, [93, 55, 89, 67, 25], ⟨57, true, (120437/1000000)⟩⟩, ⟨.polynomial 12, [90, 48, 82, 62, 31], ⟨359, true, (4647/15625)⟩⟩, ⟨.polynomial 13, [91, 44, 10, 0, 20], ⟨59, true, (55199/500000)⟩⟩, ⟨.polynomial 14, [11, 51, 85, 54, 33], ⟨158, true, (147583/500000)⟩⟩, ⟨.polynomial 15, [10, 51, 1, 54, 34], ⟨569, true, (93653/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (93653/1000000)⟩, ⟨158, true, (147583/500000)⟩, ⟨59, true, (55199/500000)⟩, ⟨359, true, (4647/15625)⟩, ⟨57, true, (120437/1000000)⟩, ⟨349, true, (237939/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨247, true, (124717/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 52, 2, 53, 35], ⟨589, true, (295497/1000000)⟩⟩, ⟨.polynomial 17, [14, 0, 88, 48, 18], ⟨59, true, (23363/200000)⟩⟩, ⟨.polynomial 18, [75, 60, 72, 67, 31], ⟨146, true, (129379/1000000)⟩⟩, ⟨.polynomial 19, [80, 50, 71, 65, 29], ⟨139, true, (3567/20000)⟩⟩, ⟨.polynomial 20, [77, 51, 72, 60, 30], ⟨149, true, (36699/250000)⟩⟩, ⟨.polynomial 21, [74, 52, 73, 6, 31], ⟨189, true, (32577/250000)⟩⟩, ⟨.polynomial 22, [16, 59, 93, 69, 40], ⟨358, true, (24649/250000)⟩⟩, ⟨.polynomial 23, [78, 1, 76, 6, 24], ⟨289, true, (143901/1000000)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (143901/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨189, true, (32577/250000)⟩, ⟨149, true, (36699/250000)⟩, ⟨139, true, (3567/20000)⟩, ⟨146, true, (129379/1000000)⟩, ⟨59, true, (23363/200000)⟩, ⟨589, true, (295497/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [14, 55, 76, 60, 26], ⟨259, true, (196167/1000000)⟩⟩, ⟨.polynomial 25, [77, 8, 1, 56, 34], ⟨189, true, (130643/1000000)⟩⟩, ⟨.polynomial 26, [68, 97, 67, 23, 19, 21, 48], ⟨168, true, (6207/62500)⟩⟩, ⟨.polynomial 27, [58, 107, 79, 15, 2, 95, 37], ⟨79, true, (46801/500000)⟩⟩, ⟨.polynomial 28, [59, 26, 80, 99, 3, 95, 38], ⟨89, true, (155199/500000)⟩⟩, ⟨.polynomial 29, [79, 93, 68, 23, 74, 101, 46], ⟨346, true, (133077/1000000)⟩⟩, ⟨.polynomial 30, [108, 81, 17, 111, 12, 90, 50], ⟨256, true, (1921/15625)⟩⟩, ⟨.polynomial 31, [62, 90, 11, 86, 18, 84, 38], ⟨289, true, (80753/500000)⟩⟩]
def state3 : List Endpoint := [⟨289, true, (80753/500000)⟩, ⟨256, true, (1921/15625)⟩, ⟨346, true, (133077/1000000)⟩, ⟨89, true, (155199/500000)⟩, ⟨79, true, (46801/500000)⟩, ⟨168, true, (6207/62500)⟩, ⟨189, true, (130643/1000000)⟩, ⟨259, true, (196167/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 0, 96, 22, 104, 83, 56], ⟨468, true, (121389/1000000)⟩⟩, ⟨.polynomial 33, [95, 68, 77, 90, 89, 82, 37], ⟨237, true, (4929/25000)⟩⟩, ⟨.polynomial 34, [90, 26, 63, 91, 89, 69, 38], ⟨278, true, (146129/1000000)⟩⟩, ⟨.polynomial 35, [80, 70, 65, 84, 79, 16, 39], ⟨367, true, (70003/500000)⟩⟩, ⟨.polynomial 36, [82, 109, 33, 6, 113, 75, 58], ⟨146, true, (151887/1000000)⟩⟩, ⟨.polynomial 37, [108, 69, 8, 75, 19, 70, 37], ⟨47, true, (38421/250000)⟩⟩, ⟨.polynomial 38, [95, 66, 17, 94, 90, 76, 49], ⟨157, true, (96459/1000000)⟩⟩, ⟨.polynomial 39, [76, 107, 110, 74, 111, 0, 58], ⟨178, true, (36269/250000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (36269/250000)⟩, ⟨157, true, (96459/1000000)⟩, ⟨47, true, (38421/250000)⟩, ⟨146, true, (151887/1000000)⟩, ⟨367, true, (70003/500000)⟩, ⟨278, true, (146129/1000000)⟩, ⟨237, true, (4929/25000)⟩, ⟨468, true, (121389/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨178, true, (36269/250000)⟩, ⟨157, true, (96459/1000000)⟩, ⟨47, true, (38421/250000)⟩, ⟨146, true, (151887/1000000)⟩, ⟨367, true, (70003/500000)⟩, ⟨278, true, (146129/1000000)⟩, ⟨237, true, (4929/25000)⟩, ⟨468, true, (121389/1000000)⟩, ⟨256, true, (1921/15625)⟩, ⟨346, true, (133077/1000000)⟩, ⟨79, true, (46801/500000)⟩, ⟨168, true, (6207/62500)⟩, ⟨189, true, (130643/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨139, true, (3567/20000)⟩, ⟨59, true, (23363/200000)⟩, ⟨569, true, (93653/1000000)⟩, ⟨57, true, (120437/1000000)⟩, ⟨349, true, (237939/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨247, true, (124717/1000000)⟩, ⟨148, true, (129419/1000000)⟩, ⟨138, true, (50981/500000)⟩, ⟨38, true, (48707/500000)⟩, ⟨56, true, (121219/1000000)⟩, ⟨15, true, (53971/500000)⟩, ⟨28, true, (51683/500000)⟩, ⟨34, true, (316681/1000000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨135, false, (437709/500000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 20, 22, 24, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 99, 102, 103, 104, 105, 106, 109, 111, 112, 113, 116, 117, 118, 119, 121, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [89, 16, 75, 76, 86, 68, 51], ⟨369, true, (71883/500000)⟩⟩, ⟨.polynomial 41, [72, 77, 82, 69, 27, 17, 52], ⟨689, true, (145173/1000000)⟩⟩, ⟨.polynomial 42, [29, 56, 69, 12, 88, 59, 47], ⟨379, true, (76561/500000)⟩⟩, ⟨.polynomial 43, [89, 56, 28, 0, 88, 57, 37], ⟨79, true, (122247/1000000)⟩⟩, ⟨.polynomial 44, [64, 0, 85, 61, 86, 58, 49], ⟨789, true, (7381/50000)⟩⟩, ⟨.polynomial 45, [72, 58, 69, 62, 71, 59, 36], ⟨379, true, (165563/1000000)⟩⟩, ⟨.polynomial 46, [94, 30, 14], ⟨25, true, (337163/1000000)⟩⟩, ⟨.polynomial 47, [91, 90, 16], ⟨34, true, (319077/1000000)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (319077/1000000)⟩, ⟨25, true, (337163/1000000)⟩, ⟨379, true, (165563/1000000)⟩, ⟨789, true, (7381/50000)⟩, ⟨79, true, (122247/1000000)⟩, ⟨379, true, (76561/500000)⟩, ⟨689, true, (145173/1000000)⟩, ⟨369, true, (71883/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [56, 25, 71], ⟨37, false, (661981/1000000)⟩⟩, ⟨.polynomial 49, [93, 87, 13], ⟨37, true, (163003/500000)⟩⟩, ⟨.polynomial 50, [94, 86, 9], ⟨39, true, (164883/500000)⟩⟩, ⟨.polynomial 51, [13, 28, 72], ⟨45, true, (367121/1000000)⟩⟩, ⟨.polynomial 52, [95, 89, 19], ⟨48, true, (307389/1000000)⟩⟩, ⟨.polynomial 53, [93, 90, 24], ⟨18, true, (4458/15625)⟩⟩, ⟨.polynomial 54, [20, 86, 77], ⟨235, true, (9579/25000)⟩⟩, ⟨.polynomial 55, [35, 87, 76], ⟨245, true, (310717/1000000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (310717/1000000)⟩, ⟨235, true, (9579/25000)⟩, ⟨18, true, (4458/15625)⟩, ⟨48, true, (307389/1000000)⟩, ⟨45, true, (367121/1000000)⟩, ⟨39, true, (164883/500000)⟩, ⟨37, true, (163003/500000)⟩, ⟨37, false, (661981/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [88, 21, 71], ⟨258, true, (332129/1000000)⟩⟩, ⟨.polynomial 57, [80, 11, 71], ⟨359, true, (351563/1000000)⟩⟩, ⟨.polynomial 58, [79, 76, 19], ⟨145, true, (282459/1000000)⟩⟩, ⟨.polynomial 59, [20, 74, 19], ⟨158, true, (66907/200000)⟩⟩, ⟨.polynomial 60, [75, 74, 15], ⟨589, true, (16681/50000)⟩⟩, ⟨.polynomial 61, [6, 59], ⟨234, true, (124723/1000000)⟩⟩, ⟨.polynomial 62, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 63, [], ⟨458, false, (249/1000)⟩⟩]
def state7 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨234, true, (124723/1000000)⟩, ⟨589, true, (16681/50000)⟩, ⟨158, true, (66907/200000)⟩, ⟨145, true, (282459/1000000)⟩, ⟨359, true, (351563/1000000)⟩, ⟨258, true, (332129/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [76, 33, 49, 113, 104, 94, 81], ⟨169, true, (31419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [76, 94, 102, 114, 18, 4, 44], ⟨346, true, (17641/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 95, 103, 115, 113, 12, 9], ⟨356, true, (414419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 96, 104, 116, 18, 34, 22], ⟨367, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [79, 97, 105, 117, 17, 13, 88], ⟨456, true, (149569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 98, 106, 118, 47, 102, 84], ⟨567, true, (9761/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [81, 99, 107, 119, 112, 14, 10], ⟨568, true, (49149/125000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (49149/125000)⟩, ⟨567, true, (9761/100000)⟩, ⟨456, true, (149569/500000)⟩, ⟨367, true, (39567/200000)⟩, ⟨356, true, (414419/1000000)⟩, ⟨346, true, (17641/100000)⟩, ⟨169, true, (31419/250000)⟩, ⟨12, false, (249/1000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 5, 115, 116, 57, 96, 13], ⟨156, true, (32889/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 5, 57, 117, 20, 98, 93], ⟨468, true, (19449/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 97, 51, 24, 21, 99, 94], ⟨478, true, (4631/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [82, 97, 115, 119, 12, 10], ⟨26, false, (26713/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, true⟩, [27, 7, 114, 120, 87, 21, 108], ⟨256, false, (429233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [81, 3, 114, 120, 25, 118], ⟨56, true, (132197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [82, 4, 115, 121, 86, 105, 51], ⟨356, false, (62949/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [83, 5, 116, 122, 82, 99], ⟨568, false, (323157/500000)⟩⟩]
def state9 : List Endpoint := [⟨568, false, (323157/500000)⟩, ⟨356, false, (62949/100000)⟩, ⟨56, true, (132197/1000000)⟩, ⟨256, false, (429233/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨478, true, (4631/40000)⟩, ⟨468, true, (19449/100000)⟩, ⟨156, true, (32889/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, false, (323157/500000)⟩, ⟨356, false, (62949/100000)⟩, ⟨56, true, (132197/1000000)⟩, ⟨256, false, (429233/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨478, true, (4631/40000)⟩, ⟨468, true, (19449/100000)⟩, ⟨156, true, (32889/200000)⟩, ⟨568, true, (49149/125000)⟩, ⟨567, true, (9761/100000)⟩, ⟨456, true, (149569/500000)⟩, ⟨367, true, (39567/200000)⟩, ⟨356, true, (414419/1000000)⟩, ⟨169, true, (31419/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨234, true, (124723/1000000)⟩, ⟨589, true, (16681/50000)⟩, ⟨158, true, (66907/200000)⟩, ⟨359, true, (351563/1000000)⟩, ⟨245, true, (310717/1000000)⟩, ⟨235, true, (9579/25000)⟩, ⟨18, true, (4458/15625)⟩, ⟨39, true, (164883/500000)⟩, ⟨25, true, (337163/1000000)⟩, ⟨689, true, (145173/1000000)⟩, ⟨369, true, (71883/500000)⟩, ⟨157, true, (96459/1000000)⟩, ⟨47, true, (38421/250000)⟩, ⟨146, true, (151887/1000000)⟩, ⟨237, true, (4929/25000)⟩, ⟨256, true, (1921/15625)⟩, ⟨189, true, (130643/1000000)⟩, ⟨358, true, (24649/250000)⟩, ⟨139, true, (3567/20000)⟩, ⟨59, true, (23363/200000)⟩, ⟨349, true, (237939/1000000)⟩, ⟨249, true, (56367/200000)⟩, ⟨148, true, (129419/1000000)⟩, ⟨138, true, (50981/500000)⟩, ⟨38, true, (48707/500000)⟩, ⟨15, true, (53971/500000)⟩, ⟨28, true, (51683/500000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109568624613/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 29, 33, 38, 39, 41, 42, 43, 46, 48, 52, 53, 54, 55, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 119, 120, 123, 124, 125, 126, 127, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [57, 6, 87, 90, 35, 71, 17], ⟨569, true, (16403/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 9, 88, 3, 97, 22, 86], ⟨236, true, (30949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [55, 77, 85, 32, 17, 66], ⟨27, false, (275003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [56, 78, 86, 33, 99, 64], ⟨37, false, (647189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [57, 79, 87, 34, 28, 97], ⟨57, true, (127637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [58, 80, 88, 35, 47, 45, 61], ⟨78, false, (126891/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [59, 81, 89, 36, 100, 29, 41], ⟨79, true, (163249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [60, 82, 90, 37, 88, 41, 75], ⟨179, true, (126587/1000000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (126587/1000000)⟩, ⟨79, true, (163249/1000000)⟩, ⟨78, false, (126891/200000)⟩, ⟨57, true, (127637/1000000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨27, false, (275003/500000)⟩, ⟨236, true, (30949/250000)⟩, ⟨569, true, (16403/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [59, 15, 90, 39, 93, 41, 47], ⟨368, true, (94951/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 22, 89, 91, 93, 46], ⟨246, true, (3863/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 23, 90, 92, 26, 88, 46], ⟨346, true, (24297/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [12, 20, 22, 86, 89, 57, 40], ⟨147, false, (301579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [58, 39, 82, 85, 32, 96], ⟨247, true, (32491/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [59, 40, 83, 86, 90, 46, 52], ⟨378, true, (5963/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [59, 80, 83, 87, 104, 16, 100], ⟨67, true, (100963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [60, 81, 84, 88, 5, 46, 95], ⟨267, true, (105303/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (105303/1000000)⟩, ⟨67, true, (100963/1000000)⟩, ⟨378, true, (5963/62500)⟩, ⟨247, true, (32491/250000)⟩, ⟨147, false, (301579/1000000)⟩, ⟨346, true, (24297/125000)⟩, ⟨246, true, (3863/31250)⟩, ⟨368, true, (94951/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [61, 82, 85, 89, 94, 92, 50], ⟨137, true, (283881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [62, 83, 86, 90, 6, 29, 43], ⟨367, true, (104517/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [63, 84, 87, 91, 56, 36, 50], ⟨178, true, (171339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [64, 85, 88, 92, 25, 27, 44], ⟨678, true, (10279/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [20, 0, 87, 29, 61, 109, 42], ⟨17, true, (31699/250000)⟩⟩, ⟨.polynomial 65, [105, 70], ⟨249, true, (65739/200000)⟩⟩, ⟨.polynomial 66, [7, 31], ⟨35, true, (705423/1000000)⟩⟩, ⟨.polynomial 67, [8, 32], ⟨58, true, (705423/1000000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (705423/1000000)⟩, ⟨35, true, (705423/1000000)⟩, ⟨249, true, (65739/200000)⟩, ⟨17, true, (31699/250000)⟩, ⟨678, true, (10279/50000)⟩, ⟨178, true, (171339/1000000)⟩, ⟨367, true, (104517/500000)⟩, ⟨137, true, (283881/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [119, 114, 14], ⟨24, true, (19351/62500)⟩⟩, ⟨.polynomial 69, [120, 27, 56], ⟨25, true, (348141/1000000)⟩⟩, ⟨.polynomial 70, [121, 11, 10], ⟨27, true, (149633/500000)⟩⟩, ⟨.polynomial 71, [118, 12, 9], ⟨37, true, (402997/1000000)⟩⟩, ⟨.polynomial 72, [56, 23, 101], ⟨45, true, (374321/1000000)⟩⟩, ⟨.polynomial 73, [119, 116, 35], ⟨48, true, (38049/100000)⟩⟩, ⟨.polynomial 74, [15, 117, 10], ⟨78, true, (399543/1000000)⟩⟩, ⟨.polynomial 75, [29, 113, 105], ⟨123, true, (77449/250000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (77449/250000)⟩, ⟨78, true, (399543/1000000)⟩, ⟨48, true, (38049/100000)⟩, ⟨45, true, (374321/1000000)⟩, ⟨37, true, (402997/1000000)⟩, ⟨27, true, (149633/500000)⟩, ⟨25, true, (348141/1000000)⟩, ⟨24, true, (19351/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [19, 115, 105], ⟨245, true, (78991/250000)⟩⟩, ⟨.polynomial 77, [64, 115, 40], ⟨125, true, (380389/1000000)⟩⟩, ⟨.polynomial 78, [116, 114, 47], ⟨129, true, (77919/250000)⟩⟩, ⟨.polynomial 79, [110, 18, 62], ⟨135, true, (23667/50000)⟩⟩, ⟨.polynomial 80, [63, 103, 17], ⟨158, true, (180399/500000)⟩⟩, ⟨.polynomial 81, [46, 104, 17], ⟨568, true, (39619/100000)⟩⟩, ⟨.polynomial 1, [134, 14, 12, 78, 99], ⟨28, true, (1421/12500)⟩⟩, ⟨.polynomial 2, [16, 127, 131, 74, 98], ⟨15, true, (23427/200000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (23427/200000)⟩, ⟨28, true, (1421/12500)⟩, ⟨568, true, (39619/100000)⟩, ⟨158, true, (180399/500000)⟩, ⟨135, true, (23667/50000)⟩, ⟨129, true, (77919/250000)⟩, ⟨125, true, (380389/1000000)⟩, ⟨245, true, (78991/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨15, true, (23427/200000)⟩, ⟨28, true, (1421/12500)⟩, ⟨568, true, (39619/100000)⟩, ⟨158, true, (180399/500000)⟩, ⟨135, true, (23667/50000)⟩, ⟨129, true, (77919/250000)⟩, ⟨125, true, (380389/1000000)⟩, ⟨245, true, (78991/250000)⟩, ⟨123, true, (77449/250000)⟩, ⟨78, true, (399543/1000000)⟩, ⟨48, true, (38049/100000)⟩, ⟨45, true, (374321/1000000)⟩, ⟨37, true, (402997/1000000)⟩, ⟨27, true, (149633/500000)⟩, ⟨25, true, (348141/1000000)⟩, ⟨24, true, (19351/62500)⟩, ⟨58, true, (705423/1000000)⟩, ⟨35, true, (705423/1000000)⟩, ⟨249, true, (65739/200000)⟩, ⟨17, true, (31699/250000)⟩, ⟨137, true, (283881/1000000)⟩, ⟨267, true, (105303/1000000)⟩, ⟨67, true, (100963/1000000)⟩, ⟨378, true, (5963/62500)⟩, ⟨147, false, (301579/1000000)⟩, ⟨368, true, (94951/1000000)⟩, ⟨179, true, (126587/1000000)⟩, ⟨79, true, (163249/1000000)⟩, ⟨78, false, (126891/200000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨27, false, (275003/500000)⟩, ⟨236, true, (30949/250000)⟩, ⟨569, true, (16403/100000)⟩, ⟨256, false, (429233/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨478, true, (4631/40000)⟩, ⟨156, true, (32889/200000)⟩, ⟨456, true, (149569/500000)⟩, ⟨356, true, (414419/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, true, (16681/50000)⟩, ⟨359, true, (351563/1000000)⟩, ⟨235, true, (9579/25000)⟩, ⟨18, true, (4458/15625)⟩, ⟨47, true, (38421/250000)⟩, ⟨358, true, (24649/250000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨48, false, (746491/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 28, 31, 32, 33, 34, 36, 37, 38, 39, 43, 44, 45, 47, 50, 52, 54, 55, 57, 59, 61, 62, 68, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [11, 88, 91, 16, 61], ⟨56, true, (134517/1000000)⟩⟩, ⟨.polynomial 82, [86, 83, 19, 84, 54], ⟨246, true, (131271/1000000)⟩⟩, ⟨.polynomial 5, [98, 48, 19, 88, 59], ⟨38, true, (99521/1000000)⟩⟩, ⟨.polynomial 6, [11, 82, 89, 83, 61], ⟨138, true, (53171/500000)⟩⟩, ⟨.polynomial 11, [18, 82, 21, 88, 61], ⟨57, true, (130409/1000000)⟩⟩, ⟨.polynomial 17, [5, 46, 21, 77, 53], ⟨59, true, (63401/500000)⟩⟩, ⟨.polynomial 83, [12, 84, 90, 10, 63], ⟨157, true, (52837/500000)⟩⟩, ⟨.polynomial 84, [14, 79, 13, 81, 57], ⟨259, true, (241071/1000000)⟩⟩]
def state15 : List Endpoint := [⟨259, true, (241071/1000000)⟩, ⟨157, true, (52837/500000)⟩, ⟨59, true, (63401/500000)⟩, ⟨57, true, (130409/1000000)⟩, ⟨138, true, (53171/500000)⟩, ⟨38, true, (99521/1000000)⟩, ⟨246, true, (131271/1000000)⟩, ⟨56, true, (134517/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [16, 80, 13, 12, 63], ⟨139, true, (106089/500000)⟩⟩, ⟨.polynomial 22, [6, 84, 25, 88, 70], ⟨358, true, (50141/500000)⟩⟩, ⟨.polynomial 85, [20, 13, 54, 85, 70], ⟨148, true, (93477/500000)⟩⟩, ⟨.polynomial 24, [29, 83, 16, 85, 65], ⟨149, true, (40057/250000)⟩⟩, ⟨.polynomial 86, [44, 108, 94, 29, 4, 104, 75], ⟨256, true, (123199/1000000)⟩⟩, ⟨.polynomial 28, [85, 14, 18, 29, 5, 57, 68], ⟨89, true, (90007/250000)⟩⟩, ⟨.polynomial 87, [4, 109, 30, 45, 11, 1, 79], ⟨268, true, (24883/200000)⟩⟩, ⟨.polynomial 30, [32, 97, 57, 110, 9, 46, 78], ⟨256, true, (27197/200000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (27197/200000)⟩, ⟨268, true, (24883/200000)⟩, ⟨89, true, (90007/250000)⟩, ⟨256, true, (123199/1000000)⟩, ⟨149, true, (40057/250000)⟩, ⟨148, true, (93477/500000)⟩, ⟨358, true, (50141/500000)⟩, ⟨139, true, (106089/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [19, 98, 57, 99, 88, 1, 49], ⟨189, true, (44353/250000)⟩⟩, ⟨.polynomial 89, [32, 95, 62, 60, 30, 98, 82], ⟨247, true, (71373/500000)⟩⟩, ⟨.polynomial 90, [44, 99, 91, 22, 6, 96, 70], ⟨147, true, (10183/100000)⟩⟩, ⟨.polynomial 91, [30, 44, 94, 111, 29, 57, 79], ⟨346, true, (230389/1000000)⟩⟩, ⟨.polynomial 92, [92, 51, 25, 58, 12, 97, 75], ⟨369, true, (49061/250000)⟩⟩, ⟨.polynomial 93, [32, 44, 96, 33, 31, 99, 81], ⟨347, true, (24783/200000)⟩⟩, ⟨.polynomial 33, [65, 3, 100, 107, 106, 102, 72], ⟨237, true, (220411/1000000)⟩⟩, ⟨.polynomial 36, [27, 114, 23, 3, 116, 60, 88], ⟨146, true, (176449/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (176449/1000000)⟩, ⟨237, true, (220411/1000000)⟩, ⟨347, true, (24783/200000)⟩, ⟨369, true, (49061/250000)⟩, ⟨346, true, (230389/1000000)⟩, ⟨147, true, (10183/100000)⟩, ⟨247, true, (71373/500000)⟩, ⟨189, true, (44353/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [40, 97, 10, 100, 18, 59, 71], ⟨47, true, (83839/500000)⟩⟩, ⟨.polynomial 94, [31, 98, 97, 7, 30, 101, 49], ⟨259, true, (64359/250000)⟩⟩, ⟨.polynomial 94, [32, 99, 98, 8, 31, 102, 80], ⟨147, true, (52923/500000)⟩⟩, ⟨.polynomial 95, [65, 37, 26, 106, 119, 102, 92], ⟨468, true, (51073/250000)⟩⟩, ⟨.polynomial 96, [18, 118, 44, 105, 25, 64, 93], ⟨168, true, (3259/31250)⟩⟩, ⟨.polynomial 39, [104, 48, 45, 2, 39, 22, 91], ⟨178, true, (91787/500000)⟩⟩, ⟨.polynomial 97, [102, 15, 35, 32, 4, 1, 85], ⟨689, true, (38961/200000)⟩⟩, ⟨.polynomial 98, [127, 102, 74, 40, 45, 54, 96], ⟨278, true, (222697/1000000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (222697/1000000)⟩, ⟨689, true, (38961/200000)⟩, ⟨178, true, (91787/500000)⟩, ⟨168, true, (3259/31250)⟩, ⟨468, true, (51073/250000)⟩, ⟨147, true, (52923/500000)⟩, ⟨259, true, (64359/250000)⟩, ⟨47, true, (83839/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨278, true, (222697/1000000)⟩, ⟨689, true, (38961/200000)⟩, ⟨178, true, (91787/500000)⟩, ⟨168, true, (3259/31250)⟩, ⟨468, true, (51073/250000)⟩, ⟨147, true, (52923/500000)⟩, ⟨259, true, (64359/250000)⟩, ⟨47, true, (83839/500000)⟩, ⟨146, true, (176449/1000000)⟩, ⟨237, true, (220411/1000000)⟩, ⟨347, true, (24783/200000)⟩, ⟨369, true, (49061/250000)⟩, ⟨346, true, (230389/1000000)⟩, ⟨247, true, (71373/500000)⟩, ⟨189, true, (44353/250000)⟩, ⟨256, true, (27197/200000)⟩, ⟨148, true, (93477/500000)⟩, ⟨358, true, (50141/500000)⟩, ⟨139, true, (106089/500000)⟩, ⟨157, true, (52837/500000)⟩, ⟨59, true, (63401/500000)⟩, ⟨57, true, (130409/1000000)⟩, ⟨138, true, (53171/500000)⟩, ⟨38, true, (99521/1000000)⟩, ⟨246, true, (131271/1000000)⟩, ⟨56, true, (134517/1000000)⟩, ⟨15, true, (23427/200000)⟩, ⟨28, true, (1421/12500)⟩, ⟨135, true, (23667/50000)⟩, ⟨129, true, (77919/250000)⟩, ⟨78, true, (399543/1000000)⟩, ⟨48, true, (38049/100000)⟩, ⟨37, true, (402997/1000000)⟩, ⟨58, true, (705423/1000000)⟩, ⟨35, true, (705423/1000000)⟩, ⟨137, true, (283881/1000000)⟩, ⟨267, true, (105303/1000000)⟩, ⟨67, true, (100963/1000000)⟩, ⟨179, true, (126587/1000000)⟩, ⟨79, true, (163249/1000000)⟩, ⟨78, false, (126891/200000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨27, false, (275003/500000)⟩, ⟨26, false, (26713/125000)⟩, ⟨156, true, (32889/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 41, 42, 44, 48, 49, 52, 53, 54, 58, 59, 60, 61, 62, 66, 68, 71, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [74, 39, 33, 72, 31, 69, 61], ⟨789, true, (33673/200000)⟩⟩, ⟨.polynomial 45, [81, 39, 29, 73, 80, 70, 51], ⟨379, true, (22351/125000)⟩⟩, ⟨.polynomial 99, [96, 92, 26], ⟨24, true, (317271/1000000)⟩⟩, ⟨.polynomial 47, [94, 93, 15], ⟨34, true, (416389/1000000)⟩⟩, ⟨.polynomial 50, [95, 90, 15], ⟨39, true, (95561/250000)⟩⟩, ⟨.polynomial 51, [12, 26, 80], ⟨45, true, (391087/1000000)⟩⟩, ⟨.polynomial 100, [0, 66, 51], ⟨48, false, (367069/500000)⟩⟩, ⟨.polynomial 52, [97, 94, 11], ⟨48, true, (97573/250000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (97573/250000)⟩, ⟨48, false, (367069/500000)⟩, ⟨45, true, (391087/1000000)⟩, ⟨39, true, (95561/250000)⟩, ⟨34, true, (416389/1000000)⟩, ⟨24, true, (317271/1000000)⟩, ⟨379, true, (22351/125000)⟩, ⟨789, true, (33673/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [97, 95, 11], ⟨18, true, (18143/62500)⟩⟩, ⟨.polynomial 101, [96, 95, 10], ⟨89, true, (76161/200000)⟩⟩, ⟨.polynomial 54, [19, 93, 87], ⟨235, true, (406411/1000000)⟩⟩, ⟨.polynomial 55, [24, 94, 86], ⟨245, true, (164373/500000)⟩⟩, ⟨.polynomial 102, [27, 94, 56], ⟨125, true, (39343/100000)⟩⟩, ⟨.polynomial 56, [96, 13, 83], ⟨258, true, (408697/1000000)⟩⟩, ⟨.polynomial 103, [91, 49, 33], ⟨135, true, (96511/200000)⟩⟩, ⟨.polynomial 57, [92, 13, 84], ⟨359, true, (45601/125000)⟩⟩]
def state20 : List Endpoint := [⟨359, true, (45601/125000)⟩, ⟨135, true, (96511/200000)⟩, ⟨258, true, (408697/1000000)⟩, ⟨125, true, (39343/100000)⟩, ⟨245, true, (164373/500000)⟩, ⟨235, true, (406411/1000000)⟩, ⟨89, true, (76161/200000)⟩, ⟨18, true, (18143/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [91, 21, 35], ⟨145, true, (7613/25000)⟩⟩, ⟨.polynomial 59, [36, 87, 19], ⟨158, true, (47781/125000)⟩⟩, ⟨.polynomial 60, [88, 87, 17], ⟨589, true, (70873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [87, 43, 109, 113, 45, 6, 2], ⟨156, true, (179631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [62, 56, 57, 114, 108, 49, 58], ⟨169, true, (6941/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 102, 107, 115, 55, 10, 5], ⟨356, true, (429039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 103, 108, 116, 54, 31, 20], ⟨367, true, (111737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [89, 104, 109, 117, 44, 106, 92], ⟨567, true, (49643/500000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (49643/500000)⟩, ⟨367, true, (111737/500000)⟩, ⟨356, true, (429039/1000000)⟩, ⟨169, true, (6941/50000)⟩, ⟨156, true, (179631/1000000)⟩, ⟨589, true, (70873/200000)⟩, ⟨158, true, (47781/125000)⟩, ⟨145, true, (7613/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 105, 110, 118, 57, 10, 5], ⟨568, true, (42249/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [91, 106, 111, 119, 55, 25, 24], ⟨678, true, (43269/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [90, 4, 51, 117, 18, 104, 100], ⟨468, true, (238701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [91, 104, 48, 59, 19, 105, 101], ⟨478, true, (62291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [91, 104, 117, 119, 35, 38, 33], ⟨467, true, (29293/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [22, 2, 116, 119, 23, 62], ⟨56, true, (17363/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [23, 3, 117, 120, 94, 110, 47], ⟨356, false, (312569/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [91, 6, 118, 1, 126, 20, 116], ⟨236, true, (15783/125000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (15783/125000)⟩, ⟨356, false, (312569/500000)⟩, ⟨56, true, (17363/125000)⟩, ⟨467, true, (29293/250000)⟩, ⟨478, true, (62291/500000)⟩, ⟨468, true, (238701/1000000)⟩, ⟨678, true, (43269/200000)⟩, ⟨568, true, (42249/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [92, 102, 62, 53, 127, 21, 117], ⟨237, true, (235909/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [73, 7, 120, 70, 100, 116, 19], ⟨256, false, (400387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [91, 111, 117, 1, 61, 57, 94], ⟨78, false, (316459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [92, 112, 118, 2, 128, 30, 55], ⟨79, true, (177259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [93, 113, 119, 3, 23, 21], ⟨157, true, (108429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [94, 114, 120, 4, 66, 55, 108], ⟨179, true, (134819/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [93, 18, 120, 53, 123, 55, 60], ⟨368, true, (95997/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [8, 15, 16, 116, 85, 106, 82], ⟨27, false, (549103/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, false, (549103/1000000)⟩, ⟨368, true, (95997/1000000)⟩, ⟨179, true, (134819/1000000)⟩, ⟨157, true, (108429/1000000)⟩, ⟨79, true, (177259/1000000)⟩, ⟨78, false, (316459/500000)⟩, ⟨256, false, (400387/1000000)⟩, ⟨237, true, (235909/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨27, false, (549103/1000000)⟩, ⟨368, true, (95997/1000000)⟩, ⟨179, true, (134819/1000000)⟩, ⟨157, true, (108429/1000000)⟩, ⟨79, true, (177259/1000000)⟩, ⟨78, false, (316459/500000)⟩, ⟨256, false, (400387/1000000)⟩, ⟨237, true, (235909/1000000)⟩, ⟨236, true, (15783/125000)⟩, ⟨356, false, (312569/500000)⟩, ⟨56, true, (17363/125000)⟩, ⟨467, true, (29293/250000)⟩, ⟨478, true, (62291/500000)⟩, ⟨468, true, (238701/1000000)⟩, ⟨568, true, (42249/100000)⟩, ⟨567, true, (49643/500000)⟩, ⟨367, true, (111737/500000)⟩, ⟨356, true, (429039/1000000)⟩, ⟨169, true, (6941/50000)⟩, ⟨156, true, (179631/1000000)⟩, ⟨589, true, (70873/200000)⟩, ⟨158, true, (47781/125000)⟩, ⟨359, true, (45601/125000)⟩, ⟨135, true, (96511/200000)⟩, ⟨245, true, (164373/500000)⟩, ⟨89, true, (76161/200000)⟩, ⟨18, true, (18143/62500)⟩, ⟨48, true, (97573/250000)⟩, ⟨48, false, (367069/500000)⟩, ⟨39, true, (95561/250000)⟩, ⟨34, true, (416389/1000000)⟩, ⟨24, true, (317271/1000000)⟩, ⟨689, true, (38961/200000)⟩, ⟨147, true, (52923/500000)⟩, ⟨259, true, (64359/250000)⟩, ⟨47, true, (83839/500000)⟩, ⟨146, true, (176449/1000000)⟩, ⟨369, true, (49061/250000)⟩, ⟨346, true, (230389/1000000)⟩, ⟨189, true, (44353/250000)⟩, ⟨256, true, (27197/200000)⟩, ⟨148, true, (93477/500000)⟩, ⟨358, true, (50141/500000)⟩, ⟨139, true, (106089/500000)⟩, ⟨59, true, (63401/500000)⟩, ⟨138, true, (53171/500000)⟩, ⟨38, true, (99521/1000000)⟩, ⟨246, true, (131271/1000000)⟩, ⟨58, true, (705423/1000000)⟩, ⟨35, true, (705423/1000000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨234, false, (163465108711/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 30, 31, 32, 33, 35, 36, 37, 41, 45, 46, 47, 48, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 73, 74, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 15, 16, 83, 49, 10], ⟨57, true, (132701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [10, 16, 17, 84, 86, 58, 37], ⟨147, false, (29343/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [59, 5, 35, 83, 86, 44, 47], ⟨378, true, (48289/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [59, 78, 81, 84, 33, 52, 32], ⟨37, true, (227419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [60, 79, 82, 85, 100, 14, 96], ⟨67, true, (4093/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [61, 80, 83, 86, 32, 53, 30], ⟨78, true, (224341/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [62, 81, 84, 87, 53, 46, 93], ⟨267, true, (27377/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 82, 85, 88, 92, 30, 50], ⟨137, true, (978/3125)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (978/3125)⟩, ⟨267, true, (27377/250000)⟩, ⟨78, true, (224341/500000)⟩, ⟨67, true, (4093/40000)⟩, ⟨37, true, (227419/500000)⟩, ⟨378, true, (48289/500000)⟩, ⟨147, false, (29343/100000)⟩, ⟨57, true, (132701/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [64, 83, 86, 89, 46, 25, 45], ⟨367, true, (62619/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [65, 84, 87, 90, 50, 30, 48], ⟨178, true, (44193/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [66, 85, 88, 91, 23, 24, 42], ⟨678, true, (12499/50000)⟩⟩, ⟨.polynomial 66, [6, 26], ⟨35, true, (708461/1000000)⟩⟩, ⟨.polynomial 67, [7, 27], ⟨58, true, (708461/1000000)⟩⟩, ⟨.polynomial 69, [112, 23, 53], ⟨25, true, (367889/1000000)⟩⟩, ⟨.polynomial 70, [113, 9, 7], ⟨27, true, (304833/1000000)⟩⟩, ⟨.polynomial 72, [50, 14, 96], ⟨45, true, (393379/1000000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (393379/1000000)⟩, ⟨27, true, (304833/1000000)⟩, ⟨25, true, (367889/1000000)⟩, ⟨58, true, (708461/1000000)⟩, ⟨35, true, (708461/1000000)⟩, ⟨678, true, (12499/50000)⟩, ⟨178, true, (44193/200000)⟩, ⟨367, true, (62619/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 73, [112, 109, 29], ⟨48, true, (424701/1000000)⟩⟩, ⟨.polynomial 104, [24, 106, 100], ⟨235, true, (421909/1000000)⟩⟩, ⟨.polynomial 75, [26, 106, 100], ⟨123, true, (39033/125000)⟩⟩, ⟨.polynomial 77, [59, 107, 38], ⟨125, true, (51077/125000)⟩⟩, ⟨.polynomial 78, [108, 107, 38], ⟨129, true, (16241/50000)⟩⟩, ⟨.polynomial 79, [104, 13, 24], ⟨135, true, (514389/1000000)⟩⟩, ⟨.polynomial 105, [105, 13, 37], ⟨356, true, (221381/500000)⟩⟩, ⟨.polynomial 106, [104, 34, 38], ⟨456, true, (154729/500000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (154729/500000)⟩, ⟨356, true, (221381/500000)⟩, ⟨135, true, (514389/1000000)⟩, ⟨129, true, (16241/50000)⟩, ⟨125, true, (51077/125000)⟩, ⟨123, true, (39033/125000)⟩, ⟨235, true, (421909/1000000)⟩, ⟨48, true, (424701/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [27, 100, 14], ⟨158, true, (211197/500000)⟩⟩, ⟨.polynomial 81, [40, 101, 14], ⟨568, true, (221133/500000)⟩⟩, ⟨.polynomial 1, [126, 13, 12, 72, 97], ⟨28, true, (58543/500000)⟩⟩, ⟨.polynomial 2, [15, 121, 125, 71, 96], ⟨15, true, (30199/250000)⟩⟩, ⟨.polynomial 4, [12, 121, 124, 15, 56], ⟨56, true, (6979/50000)⟩⟩, ⟨.polynomial 5, [129, 71, 17, 120, 93], ⟨38, true, (50053/500000)⟩⟩, ⟨.polynomial 6, [11, 114, 121, 115, 95], ⟨138, true, (106693/1000000)⟩⟩, ⟨.polynomial 107, [19, 46, 2, 114, 40], ⟨57, true, (33321/250000)⟩⟩]
def state27 : List Endpoint := [⟨57, true, (33321/250000)⟩, ⟨138, true, (106693/1000000)⟩, ⟨38, true, (50053/500000)⟩, ⟨56, true, (6979/50000)⟩, ⟨15, true, (30199/250000)⟩, ⟨28, true, (58543/500000)⟩, ⟨568, true, (221133/500000)⟩, ⟨158, true, (211197/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨57, true, (33321/250000)⟩, ⟨138, true, (106693/1000000)⟩, ⟨38, true, (50053/500000)⟩, ⟨56, true, (6979/50000)⟩, ⟨15, true, (30199/250000)⟩, ⟨28, true, (58543/500000)⟩, ⟨568, true, (221133/500000)⟩, ⟨158, true, (211197/500000)⟩, ⟨456, true, (154729/500000)⟩, ⟨356, true, (221381/500000)⟩, ⟨135, true, (514389/1000000)⟩, ⟨129, true, (16241/50000)⟩, ⟨125, true, (51077/125000)⟩, ⟨123, true, (39033/125000)⟩, ⟨235, true, (421909/1000000)⟩, ⟨48, true, (424701/1000000)⟩, ⟨45, true, (393379/1000000)⟩, ⟨27, true, (304833/1000000)⟩, ⟨25, true, (367889/1000000)⟩, ⟨58, true, (708461/1000000)⟩, ⟨35, true, (708461/1000000)⟩, ⟨678, true, (12499/50000)⟩, ⟨178, true, (44193/200000)⟩, ⟨367, true, (62619/250000)⟩, ⟨137, true, (978/3125)⟩, ⟨267, true, (27377/250000)⟩, ⟨78, true, (224341/500000)⟩, ⟨67, true, (4093/40000)⟩, ⟨37, true, (227419/500000)⟩, ⟨378, true, (48289/500000)⟩, ⟨147, false, (29343/100000)⟩, ⟨27, false, (549103/1000000)⟩, ⟨368, true, (95997/1000000)⟩, ⟨179, true, (134819/1000000)⟩, ⟨79, true, (177259/1000000)⟩, ⟨78, false, (316459/500000)⟩, ⟨256, false, (400387/1000000)⟩, ⟨236, true, (15783/125000)⟩, ⟨478, true, (62291/500000)⟩, ⟨156, true, (179631/1000000)⟩, ⟨589, true, (70873/200000)⟩, ⟨359, true, (45601/125000)⟩, ⟨245, true, (164373/500000)⟩, ⟨89, true, (76161/200000)⟩, ⟨18, true, (18143/62500)⟩, ⟨48, false, (367069/500000)⟩, ⟨24, true, (317271/1000000)⟩, ⟨259, true, (64359/250000)⟩, ⟨47, true, (83839/500000)⟩, ⟨256, true, (27197/200000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨259, false, (733493/1000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 44, 51, 52, 54, 56, 57, 58, 60, 63, 66, 67, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [4, 40, 19, 76, 55], ⟨59, true, (131659/1000000)⟩⟩, ⟨.polynomial 83, [13, 83, 89, 11, 65], ⟨157, true, (114249/1000000)⟩⟩, ⟨.polynomial 19, [15, 78, 13, 12, 64], ⟨139, true, (14749/62500)⟩⟩, ⟨.polynomial 22, [5, 82, 22, 86, 48], ⟨358, true, (25607/250000)⟩⟩, ⟨.polynomial 85, [19, 11, 48, 83, 70], ⟨148, true, (117771/500000)⟩⟩, ⟨.polynomial 108, [81, 102, 16, 8, 52, 98, 67], ⟨69, true, (93767/1000000)⟩⟩, ⟨.polynomial 109, [48, 97, 14, 11, 55, 21, 72], ⟨246, true, (71077/500000)⟩⟩, ⟨.polynomial 110, [7, 97, 82, 105, 33, 21, 73], ⟨237, true, (12003/50000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (12003/50000)⟩, ⟨246, true, (71077/500000)⟩, ⟨69, true, (93767/1000000)⟩, ⟨148, true, (117771/500000)⟩, ⟨358, true, (25607/250000)⟩, ⟨139, true, (14749/62500)⟩, ⟨157, true, (114249/1000000)⟩, ⟨59, true, (131659/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [4, 105, 27, 45, 10, 57, 78], ⟨268, true, (64307/500000)⟩⟩, ⟨.polynomial 30, [29, 95, 50, 106, 8, 46, 77], ⟨256, true, (8681/62500)⟩⟩, ⟨.polynomial 88, [17, 96, 50, 97, 86, 1, 46], ⟨189, true, (42059/200000)⟩⟩, ⟨.polynomial 89, [57, 93, 59, 25, 28, 96, 81], ⟨247, true, (157899/1000000)⟩⟩, ⟨.polynomial 91, [28, 44, 91, 107, 27, 21, 78], ⟨346, true, (66893/250000)⟩⟩, ⟨.polynomial 92, [89, 50, 24, 22, 60, 94, 75], ⟨369, true, (215983/1000000)⟩⟩, ⟨.polynomial 93, [30, 43, 93, 42, 29, 96, 80], ⟨347, true, (13671/100000)⟩⟩, ⟨.polynomial 36, [25, 109, 19, 2, 111, 23, 85], ⟨146, true, (190193/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (190193/1000000)⟩, ⟨347, true, (13671/100000)⟩, ⟨369, true, (215983/1000000)⟩, ⟨346, true, (66893/250000)⟩, ⟨247, true, (157899/1000000)⟩, ⟨189, true, (42059/200000)⟩, ⟨256, true, (8681/62500)⟩, ⟨268, true, (64307/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [35, 93, 59, 96, 15, 54, 70], ⟨47, true, (4337/25000)⟩⟩, ⟨.polynomial 94, [29, 94, 93, 5, 28, 97, 47], ⟨259, true, (113/400)⟩⟩, ⟨.polynomial 94, [30, 95, 94, 6, 29, 98, 79], ⟨147, true, (28253/250000)⟩⟩, ⟨.polynomial 95, [28, 34, 22, 102, 114, 98, 89], ⟨468, true, (23951/100000)⟩⟩, ⟨.polynomial 96, [16, 113, 39, 101, 22, 59, 90], ⟨168, true, (21337/200000)⟩⟩, ⟨.polynomial 111, [119, 27, 35, 112, 39, 53, 91], ⟨268, true, (132147/1000000)⟩⟩, ⟨.polynomial 97, [98, 0, 33, 28, 4, 1, 84], ⟨689, true, (6997/31250)⟩⟩, ⟨.polynomial 98, [121, 98, 37, 49, 41, 52, 93], ⟨278, true, (266709/1000000)⟩⟩]
def state30 : List Endpoint := [⟨278, true, (266709/1000000)⟩, ⟨689, true, (6997/31250)⟩, ⟨268, true, (132147/1000000)⟩, ⟨168, true, (21337/200000)⟩, ⟨468, true, (23951/100000)⟩, ⟨147, true, (28253/250000)⟩, ⟨259, true, (113/400)⟩, ⟨47, true, (4337/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [103, 58, 43, 101, 39, 98, 91], ⟨789, true, (176621/1000000)⟩⟩, ⟨.polynomial 45, [110, 58, 35, 102, 109, 99, 82], ⟨379, true, (187423/1000000)⟩⟩, ⟨.polynomial 99, [123, 120, 19], ⟨24, true, (164077/500000)⟩⟩, ⟨.polynomial 112, [124, 21, 113], ⟨29, true, (279767/1000000)⟩⟩, ⟨.polynomial 47, [123, 122, 15], ⟨34, true, (113393/250000)⟩⟩, ⟨.polynomial 50, [124, 23, 15], ⟨39, true, (1611/4000)⟩⟩, ⟨.polynomial 51, [13, 30, 110], ⟨45, true, (99941/250000)⟩⟩, ⟨.polynomial 100, [0, 97, 83], ⟨48, false, (725461/1000000)⟩⟩]
def state31 : List Endpoint := [⟨48, false, (725461/1000000)⟩, ⟨45, true, (99941/250000)⟩, ⟨39, true, (1611/4000)⟩, ⟨34, true, (113393/250000)⟩, ⟨29, true, (279767/1000000)⟩, ⟨24, true, (164077/500000)⟩, ⟨379, true, (187423/1000000)⟩, ⟨789, true, (176621/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [126, 123, 12], ⟨48, true, (42551/100000)⟩⟩, ⟨.polynomial 53, [126, 124, 12], ⟨18, true, (58537/200000)⟩⟩, ⟨.polynomial 101, [125, 28, 11], ⟨89, true, (410671/1000000)⟩⟩, ⟨.polynomial 54, [27, 123, 117], ⟨235, true, (21303/50000)⟩⟩, ⟨.polynomial 55, [24, 124, 116], ⟨245, true, (343899/1000000)⟩⟩, ⟨.polynomial 102, [27, 124, 76], ⟨125, true, (411527/1000000)⟩⟩, ⟨.polynomial 56, [126, 14, 113], ⟨258, true, (452709/1000000)⟩⟩, ⟨.polynomial 103, [121, 63, 37], ⟨135, true, (520209/1000000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (520209/1000000)⟩, ⟨258, true, (452709/1000000)⟩, ⟨125, true, (411527/1000000)⟩, ⟨245, true, (343899/1000000)⟩, ⟨235, true, (21303/50000)⟩, ⟨89, true, (410671/1000000)⟩, ⟨18, true, (58537/200000)⟩, ⟨48, true, (42551/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨135, true, (520209/1000000)⟩, ⟨258, true, (452709/1000000)⟩, ⟨125, true, (411527/1000000)⟩, ⟨245, true, (343899/1000000)⟩, ⟨235, true, (21303/50000)⟩, ⟨89, true, (410671/1000000)⟩, ⟨18, true, (58537/200000)⟩, ⟨48, true, (42551/100000)⟩, ⟨48, false, (725461/1000000)⟩, ⟨45, true, (99941/250000)⟩, ⟨39, true, (1611/4000)⟩, ⟨34, true, (113393/250000)⟩, ⟨29, true, (279767/1000000)⟩, ⟨24, true, (164077/500000)⟩, ⟨379, true, (187423/1000000)⟩, ⟨789, true, (176621/1000000)⟩, ⟨689, true, (6997/31250)⟩, ⟨268, true, (132147/1000000)⟩, ⟨168, true, (21337/200000)⟩, ⟨147, true, (28253/250000)⟩, ⟨259, true, (113/400)⟩, ⟨47, true, (4337/25000)⟩, ⟨146, true, (190193/1000000)⟩, ⟨347, true, (13671/100000)⟩, ⟨369, true, (215983/1000000)⟩, ⟨346, true, (66893/250000)⟩, ⟨189, true, (42059/200000)⟩, ⟨256, true, (8681/62500)⟩, ⟨246, true, (71077/500000)⟩, ⟨69, true, (93767/1000000)⟩, ⟨148, true, (117771/500000)⟩, ⟨358, true, (25607/250000)⟩, ⟨139, true, (14749/62500)⟩, ⟨157, true, (114249/1000000)⟩, ⟨59, true, (131659/1000000)⟩, ⟨57, true, (33321/250000)⟩, ⟨138, true, (106693/1000000)⟩, ⟨38, true, (50053/500000)⟩, ⟨56, true, (6979/50000)⟩, ⟨15, true, (30199/250000)⟩, ⟨568, true, (221133/500000)⟩, ⟨356, true, (221381/500000)⟩, ⟨129, true, (16241/50000)⟩, ⟨58, true, (708461/1000000)⟩, ⟨35, true, (708461/1000000)⟩, ⟨678, true, (12499/50000)⟩, ⟨178, true, (44193/200000)⟩, ⟨367, true, (62619/250000)⟩, ⟨267, true, (27377/250000)⟩, ⟨78, true, (224341/500000)⟩, ⟨67, true, (4093/40000)⟩, ⟨37, true, (227419/500000)⟩, ⟨27, false, (549103/1000000)⟩, ⟨179, true, (134819/1000000)⟩, ⟨78, false, (316459/500000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨34, false, (415466672353/500000000000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 49, 51, 59, 60, 61, 62, 63, 65, 66, 67, 68, 71, 73, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [86, 14, 78], ⟨359, true, (373423/1000000)⟩⟩, ⟨.polynomial 58, [85, 20, 34], ⟨145, true, (320261/1000000)⟩⟩, ⟨.polynomial 59, [35, 81, 48], ⟨158, true, (214107/500000)⟩⟩, ⟨.polynomial 60, [82, 81, 18], ⟨589, true, (362621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [56, 52, 54, 105, 100, 46, 57], ⟨169, true, (71641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 95, 34, 106, 40, 97, 83], ⟨567, true, (99769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 31, 104, 105, 45, 6, 4], ⟨156, true, (187823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 48, 45, 106, 14, 94, 90], ⟨468, true, (130587/500000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (130587/500000)⟩, ⟨156, true, (187823/1000000)⟩, ⟨567, true, (99769/1000000)⟩, ⟨169, true, (71641/500000)⟩, ⟨589, true, (362621/1000000)⟩, ⟨158, true, (214107/500000)⟩, ⟨145, true, (320261/1000000)⟩, ⟨359, true, (373423/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 94, 43, 59, 15, 95, 91], ⟨478, true, (32081/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [82, 94, 106, 108, 30, 32, 28], ⟨467, true, (62471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [65, 57, 60, 109, 47, 64], ⟨68, false, (27207/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [19, 3, 106, 109, 20, 54], ⟨56, true, (35517/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [20, 4, 107, 110, 86, 101, 43], ⟨356, false, (62187/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [21, 5, 108, 111, 47, 95, 9], ⟨569, true, (36031/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 54, 109, 2, 116, 18, 108], ⟨236, true, (2567/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [85, 94, 64, 50, 117, 19, 109], ⟨237, true, (263547/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (263547/1000000)⟩, ⟨236, true, (2567/20000)⟩, ⟨569, true, (36031/200000)⟩, ⟨356, false, (62187/100000)⟩, ⟨56, true, (35517/250000)⟩, ⟨68, false, (27207/100000)⟩, ⟨467, true, (62471/500000)⟩, ⟨478, true, (32081/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [70, 61, 111, 66, 93, 108, 17], ⟨256, false, (97551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [85, 103, 109, 1, 29, 27, 51], ⟨79, true, (183547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [86, 104, 110, 2, 20, 18], ⟨157, true, (11533/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [87, 105, 111, 3, 61, 51, 99], ⟨179, true, (139393/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [86, 13, 111, 47, 114, 51, 56], ⟨368, true, (96343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [8, 15, 68, 107, 79, 98, 77], ⟨27, false, (27401/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 16, 69, 108, 66, 10], ⟨57, true, (134907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 17, 70, 109, 60, 93, 12], ⟨78, false, (314619/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, false, (314619/500000)⟩, ⟨57, true, (134907/1000000)⟩, ⟨27, false, (27401/50000)⟩, ⟨368, true, (96343/1000000)⟩, ⟨179, true, (139393/1000000)⟩, ⟨157, true, (11533/100000)⟩, ⟨79, true, (183547/1000000)⟩, ⟨256, false, (97551/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [11, 18, 71, 110, 112, 86, 46], ⟨147, false, (144593/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [12, 19, 72, 111, 61, 85, 43], ⟨178, false, (26829/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [88, 7, 45, 110, 113, 57, 62], ⟨378, true, (2429/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [88, 105, 108, 111, 38, 71, 37], ⟨37, true, (29699/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [89, 106, 109, 112, 126, 16, 57], ⟨67, true, (25781/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [90, 107, 110, 113, 36, 72, 34], ⟨78, true, (94837/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [91, 108, 111, 114, 58, 57, 120], ⟨267, true, (11231/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [92, 109, 112, 115, 119, 31, 63], ⟨137, true, (334743/1000000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (334743/1000000)⟩, ⟨267, true, (11231/100000)⟩, ⟨78, true, (94837/200000)⟩, ⟨67, true, (25781/250000)⟩, ⟨37, true, (29699/62500)⟩, ⟨378, true, (2429/25000)⟩, ⟨178, false, (26829/50000)⟩, ⟨147, false, (144593/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨137, true, (334743/1000000)⟩, ⟨267, true, (11231/100000)⟩, ⟨78, true, (94837/200000)⟩, ⟨67, true, (25781/250000)⟩, ⟨37, true, (29699/62500)⟩, ⟨378, true, (2429/25000)⟩, ⟨178, false, (26829/50000)⟩, ⟨147, false, (144593/500000)⟩, ⟨78, false, (314619/500000)⟩, ⟨57, true, (134907/1000000)⟩, ⟨27, false, (27401/50000)⟩, ⟨368, true, (96343/1000000)⟩, ⟨179, true, (139393/1000000)⟩, ⟨157, true, (11533/100000)⟩, ⟨79, true, (183547/1000000)⟩, ⟨256, false, (97551/250000)⟩, ⟨237, true, (263547/1000000)⟩, ⟨236, true, (2567/20000)⟩, ⟨569, true, (36031/200000)⟩, ⟨356, false, (62187/100000)⟩, ⟨56, true, (35517/250000)⟩, ⟨467, true, (62471/500000)⟩, ⟨478, true, (32081/250000)⟩, ⟨468, true, (130587/500000)⟩, ⟨156, true, (187823/1000000)⟩, ⟨567, true, (99769/1000000)⟩, ⟨169, true, (71641/500000)⟩, ⟨589, true, (362621/1000000)⟩, ⟨158, true, (214107/500000)⟩, ⟨359, true, (373423/1000000)⟩, ⟨245, true, (343899/1000000)⟩, ⟨89, true, (410671/1000000)⟩, ⟨18, true, (58537/200000)⟩, ⟨48, false, (725461/1000000)⟩, ⟨24, true, (164077/500000)⟩, ⟨789, true, (176621/1000000)⟩, ⟨689, true, (6997/31250)⟩, ⟨268, true, (132147/1000000)⟩, ⟨259, true, (113/400)⟩, ⟨47, true, (4337/25000)⟩, ⟨369, true, (215983/1000000)⟩, ⟨346, true, (66893/250000)⟩, ⟨189, true, (42059/200000)⟩, ⟨256, true, (8681/62500)⟩, ⟨148, true, (117771/500000)⟩, ⟨358, true, (25607/250000)⟩, ⟨59, true, (131659/1000000)⟩, ⟨38, true, (50053/500000)⟩, ⟨568, true, (221133/500000)⟩, ⟨356, true, (221381/500000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨235, false, (375667/500000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35, 37, 38, 40, 45, 47, 48, 49, 52, 53, 56, 57, 58, 59, 62, 63, 66, 69, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 71, 74, 77, 41, 49, 40], ⟨367, true, (34067/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [57, 72, 75, 78, 45, 29, 43], ⟨178, true, (259697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [58, 73, 76, 79, 25, 50, 38], ⟨678, true, (137919/500000)⟩⟩, ⟨.polynomial 66, [6, 28], ⟨35, true, (709743/1000000)⟩⟩, ⟨.polynomial 67, [7, 29], ⟨58, true, (709743/1000000)⟩⟩, ⟨.polynomial 69, [99, 25, 48], ⟨25, true, (93491/250000)⟩⟩, ⟨.polynomial 70, [100, 9, 7], ⟨27, true, (154217/500000)⟩⟩, ⟨.polynomial 72, [46, 16, 84], ⟨45, true, (401387/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (401387/1000000)⟩, ⟨27, true, (154217/500000)⟩, ⟨25, true, (93491/250000)⟩, ⟨58, true, (709743/1000000)⟩, ⟨35, true, (709743/1000000)⟩, ⟨678, true, (137919/500000)⟩, ⟨178, true, (259697/1000000)⟩, ⟨367, true, (34067/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [99, 96, 31], ⟨48, true, (223587/500000)⟩⟩, ⟨.polynomial 104, [25, 94, 88], ⟨235, true, (449547/1000000)⟩⟩, ⟨.polynomial 75, [27, 94, 88], ⟨123, true, (6287/20000)⟩⟩, ⟨.polynomial 77, [54, 95, 35], ⟨125, true, (419719/1000000)⟩⟩, ⟨.polynomial 78, [96, 95, 38], ⟨129, true, (164641/500000)⟩⟩, ⟨.polynomial 79, [92, 13, 26], ⟨135, true, (543073/1000000)⟩⟩, ⟨.polynomial 105, [93, 13, 39], ⟨356, true, (93061/200000)⟩⟩, ⟨.polynomial 106, [92, 36, 40], ⟨456, true, (317711/1000000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (317711/1000000)⟩, ⟨356, true, (93061/200000)⟩, ⟨135, true, (543073/1000000)⟩, ⟨129, true, (164641/500000)⟩, ⟨125, true, (419719/1000000)⟩, ⟨123, true, (6287/20000)⟩, ⟨235, true, (449547/1000000)⟩, ⟨48, true, (223587/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 80, [29, 88, 14], ⟨158, true, (468027/1000000)⟩⟩, ⟨.polynomial 81, [42, 89, 14], ⟨568, true, (468607/1000000)⟩⟩, ⟨.polynomial 1, [113, 13, 12, 65, 87], ⟨28, true, (118163/1000000)⟩⟩, ⟨.polynomial 2, [15, 108, 112, 65, 86], ⟨15, true, (24511/200000)⟩⟩, ⟨.polynomial 4, [12, 108, 111, 15, 53], ⟨56, true, (3561/25000)⟩⟩, ⟨.polynomial 5, [116, 66, 17, 108, 84], ⟨38, true, (10053/100000)⟩⟩, ⟨.polynomial 113, [11, 67, 109, 8, 85], ⟨138, true, (27519/250000)⟩⟩, ⟨.polynomial 107, [19, 48, 2, 102, 42], ⟨57, true, (2112/15625)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (2112/15625)⟩, ⟨138, true, (27519/250000)⟩, ⟨38, true, (10053/100000)⟩, ⟨56, true, (3561/25000)⟩, ⟨15, true, (24511/200000)⟩, ⟨28, true, (118163/1000000)⟩, ⟨568, true, (468607/1000000)⟩, ⟨158, true, (468027/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [4, 51, 19, 97, 79], ⟨59, true, (16723/125000)⟩⟩, ⟨.polynomial 83, [13, 104, 110, 11, 88], ⟨157, true, (59587/500000)⟩⟩, ⟨.polynomial 19, [15, 99, 13, 12, 87], ⟨139, true, (31293/125000)⟩⟩, ⟨.polynomial 22, [5, 103, 22, 107, 60], ⟨358, true, (1623/15625)⟩⟩, ⟨.polynomial 85, [19, 11, 60, 104, 93], ⟨148, true, (134959/500000)⟩⟩, ⟨.polynomial 108, [102, 123, 16, 8, 67, 119, 90], ⟨69, true, (49227/500000)⟩⟩, ⟨.polynomial 109, [60, 118, 14, 11, 73, 21, 95], ⟨246, true, (150229/1000000)⟩⟩, ⟨.polynomial 110, [7, 118, 103, 126, 33, 21, 96], ⟨237, true, (267497/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (267497/1000000)⟩, ⟨246, true, (150229/1000000)⟩, ⟨69, true, (49227/500000)⟩, ⟨148, true, (134959/500000)⟩, ⟨358, true, (1623/15625)⟩, ⟨139, true, (31293/125000)⟩, ⟨157, true, (59587/500000)⟩, ⟨59, true, (16723/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 114, [18, 115, 105, 49, 61, 116, 90], ⟨256, true, (140827/1000000)⟩⟩, ⟨.polynomial 88, [16, 116, 60, 117, 106, 70, 48], ⟨189, true, (229469/1000000)⟩⟩, ⟨.polynomial 89, [68, 113, 73, 24, 27, 116, 103], ⟨247, true, (167841/1000000)⟩⟩, ⟨.polynomial 91, [27, 46, 111, 127, 26, 20, 100], ⟨346, true, (72867/250000)⟩⟩, ⟨.polynomial 92, [109, 53, 23, 21, 74, 114, 97], ⟨369, true, (23033/100000)⟩⟩, ⟨.polynomial 93, [29, 42, 113, 41, 28, 116, 102], ⟨347, true, (35601/250000)⟩⟩, ⟨.polynomial 36, [24, 129, 18, 2, 131, 22, 107], ⟨146, true, (199753/1000000)⟩⟩, ⟨.polynomial 37, [34, 113, 70, 116, 14, 61, 93], ⟨47, true, (178877/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (178877/1000000)⟩, ⟨146, true, (199753/1000000)⟩, ⟨347, true, (35601/250000)⟩, ⟨369, true, (23033/100000)⟩, ⟨346, true, (72867/250000)⟩, ⟨247, true, (167841/1000000)⟩, ⟨189, true, (229469/1000000)⟩, ⟨256, true, (140827/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, true, (178877/1000000)⟩, ⟨146, true, (199753/1000000)⟩, ⟨347, true, (35601/250000)⟩, ⟨369, true, (23033/100000)⟩, ⟨346, true, (72867/250000)⟩, ⟨247, true, (167841/1000000)⟩, ⟨189, true, (229469/1000000)⟩, ⟨256, true, (140827/1000000)⟩, ⟨237, true, (267497/1000000)⟩, ⟨246, true, (150229/1000000)⟩, ⟨69, true, (49227/500000)⟩, ⟨148, true, (134959/500000)⟩, ⟨358, true, (1623/15625)⟩, ⟨139, true, (31293/125000)⟩, ⟨157, true, (59587/500000)⟩, ⟨57, true, (2112/15625)⟩, ⟨138, true, (27519/250000)⟩, ⟨38, true, (10053/100000)⟩, ⟨56, true, (3561/25000)⟩, ⟨15, true, (24511/200000)⟩, ⟨568, true, (468607/1000000)⟩, ⟨356, true, (93061/200000)⟩, ⟨135, true, (543073/1000000)⟩, ⟨129, true, (164641/500000)⟩, ⟨125, true, (419719/1000000)⟩, ⟨235, true, (449547/1000000)⟩, ⟨48, true, (223587/500000)⟩, ⟨25, true, (93491/250000)⟩, ⟨58, true, (709743/1000000)⟩, ⟨35, true, (709743/1000000)⟩, ⟨678, true, (137919/500000)⟩, ⟨178, true, (259697/1000000)⟩, ⟨367, true, (34067/125000)⟩, ⟨137, true, (334743/1000000)⟩, ⟨267, true, (11231/100000)⟩, ⟨78, true, (94837/200000)⟩, ⟨67, true, (25781/250000)⟩, ⟨37, true, (29699/62500)⟩, ⟨378, true, (2429/25000)⟩, ⟨178, false, (26829/50000)⟩, ⟨147, false, (144593/500000)⟩, ⟨78, false, (314619/500000)⟩, ⟨27, false, (27401/50000)⟩, ⟨368, true, (96343/1000000)⟩, ⟨179, true, (139393/1000000)⟩, ⟨79, true, (183547/1000000)⟩, ⟨569, true, (36031/200000)⟩, ⟨356, false, (62187/100000)⟩, ⟨478, true, (32081/250000)⟩, ⟨156, true, (187823/1000000)⟩, ⟨567, true, (99769/1000000)⟩, ⟨789, true, (176621/1000000)⟩, ⟨689, true, (6997/31250)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨345, true, (62291/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 58, 59, 62, 64, 65, 75, 76, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 94, [24, 76, 75, 5, 23, 79, 40], ⟨259, true, (294849/1000000)⟩⟩, ⟨.polynomial 115, [23, 77, 76, 3, 14, 80, 63], ⟨147, true, (118653/1000000)⟩⟩, ⟨.polynomial 116, [22, 78, 54, 81, 48, 50, 59], ⟨467, true, (25799/200000)⟩⟩, ⟨.polynomial 95, [24, 29, 21, 85, 97, 81, 74], ⟨468, true, (52539/200000)⟩⟩, ⟨.polynomial 96, [16, 96, 32, 84, 21, 53, 75], ⟨168, true, (108003/1000000)⟩⟩, ⟨.polynomial 111, [102, 25, 30, 95, 32, 48, 76], ⟨268, true, (17337/125000)⟩⟩, ⟨.polynomial 97, [81, 0, 29, 26, 5, 1, 70], ⟨689, true, (239501/1000000)⟩⟩, ⟨.polynomial 98, [104, 81, 32, 42, 34, 45, 78], ⟨278, true, (294889/1000000)⟩⟩]
def state42 : List Endpoint := [⟨278, true, (294889/1000000)⟩, ⟨689, true, (239501/1000000)⟩, ⟨268, true, (17337/125000)⟩, ⟨168, true, (108003/1000000)⟩, ⟨468, true, (52539/200000)⟩, ⟨467, true, (25799/200000)⟩, ⟨147, true, (118653/1000000)⟩, ⟨259, true, (294849/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 117, [27, 59, 83, 43, 99, 82, 47], ⟨59, true, (34661/250000)⟩⟩, ⟨.polynomial 44, [87, 54, 37, 85, 35, 82, 77], ⟨789, true, (180671/1000000)⟩⟩, ⟨.polynomial 45, [94, 54, 32, 86, 93, 83, 70], ⟨379, true, (193183/1000000)⟩⟩, ⟨.polynomial 118, [67, 82, 36], ⟨25, false, (674871/1000000)⟩⟩, ⟨.polynomial 118, [68, 39, 83], ⟨235, false, (375227/500000)⟩⟩, ⟨.polynomial 99, [109, 106, 22], ⟨24, true, (336229/1000000)⟩⟩, ⟨.polynomial 46, [110, 32, 21], ⟨25, true, (376267/1000000)⟩⟩, ⟨.polynomial 112, [111, 25, 100], ⟨29, true, (142227/500000)⟩⟩]
def state43 : List Endpoint := [⟨29, true, (142227/500000)⟩, ⟨25, true, (376267/1000000)⟩, ⟨24, true, (336229/1000000)⟩, ⟨235, false, (375227/500000)⟩, ⟨25, false, (674871/1000000)⟩, ⟨379, true, (193183/1000000)⟩, ⟨789, true, (180671/1000000)⟩, ⟨59, true, (34661/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [110, 109, 20], ⟨34, true, (119367/250000)⟩⟩, ⟨.polynomial 119, [88, 35, 38], ⟨36, false, (267673/1000000)⟩⟩, ⟨.polynomial 50, [112, 28, 21], ⟨39, true, (52723/125000)⟩⟩, ⟨.polynomial 51, [19, 34, 98], ⟨45, true, (81409/200000)⟩⟩, ⟨.polynomial 100, [46, 87, 75], ⟨45, false, (678051/1000000)⟩⟩, ⟨.polynomial 100, [1, 88, 76], ⟨48, false, (35909/50000)⟩⟩, ⟨.polynomial 52, [115, 112, 18], ⟨48, true, (89739/200000)⟩⟩, ⟨.polynomial 53, [115, 113, 18], ⟨18, true, (294003/1000000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (294003/1000000)⟩, ⟨48, true, (89739/200000)⟩, ⟨48, false, (35909/50000)⟩, ⟨45, false, (678051/1000000)⟩, ⟨45, true, (81409/200000)⟩, ⟨39, true, (52723/125000)⟩, ⟨36, false, (267673/1000000)⟩, ⟨34, true, (119367/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 101, [114, 34, 17], ⟨89, true, (86191/200000)⟩⟩, ⟨.polynomial 54, [33, 112, 106], ⟨235, true, (453497/1000000)⟩⟩, ⟨.polynomial 55, [31, 113, 105], ⟨245, true, (353841/1000000)⟩⟩, ⟨.polynomial 102, [34, 113, 76], ⟨125, true, (8433/20000)⟩⟩, ⟨.polynomial 56, [115, 20, 102], ⟨258, true, (480889/1000000)⟩⟩, ⟨.polynomial 120, [115, 23, 24], ⟨128, true, (339699/1000000)⟩⟩, ⟨.polynomial 103, [111, 63, 44], ⟨135, true, (546917/1000000)⟩⟩, ⟨.polynomial 57, [112, 20, 104], ⟨359, true, (379183/1000000)⟩⟩]
def state45 : List Endpoint := [⟨359, true, (379183/1000000)⟩, ⟨135, true, (546917/1000000)⟩, ⟨128, true, (339699/1000000)⟩, ⟨258, true, (480889/1000000)⟩, ⟨125, true, (8433/20000)⟩, ⟨245, true, (353841/1000000)⟩, ⟨235, true, (453497/1000000)⟩, ⟨89, true, (86191/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [111, 30, 46], ⟨145, true, (330827/1000000)⟩⟩, ⟨.polynomial 121, [112, 30, 83], ⟨456, true, (80441/250000)⟩⟩, ⟨.polynomial 59, [48, 108, 65], ⟨158, true, (471871/1000000)⟩⟩, ⟨.polynomial 60, [109, 108, 25], ⟨589, true, (366671/1000000)⟩⟩, ⟨.polynomial 122, [2, 83], ⟨345, true, (126167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [79, 71, 73, 133, 128, 60, 81], ⟨169, true, (29067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [110, 123, 48, 134, 53, 125, 111], ⟨567, true, (50043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [110, 60, 57, 133, 16, 121, 117], ⟨468, true, (14103/50000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (14103/50000)⟩, ⟨567, true, (50043/500000)⟩, ⟨169, true, (29067/200000)⟩, ⟨345, true, (126167/1000000)⟩, ⟨589, true, (366671/1000000)⟩, ⟨158, true, (471871/1000000)⟩, ⟨456, true, (80441/250000)⟩, ⟨145, true, (330827/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (14103/50000)⟩, ⟨567, true, (50043/500000)⟩, ⟨169, true, (29067/200000)⟩, ⟨345, true, (126167/1000000)⟩, ⟨589, true, (366671/1000000)⟩, ⟨158, true, (471871/1000000)⟩, ⟨145, true, (330827/1000000)⟩, ⟨359, true, (379183/1000000)⟩, ⟨135, true, (546917/1000000)⟩, ⟨128, true, (339699/1000000)⟩, ⟨258, true, (480889/1000000)⟩, ⟨125, true, (8433/20000)⟩, ⟨245, true, (353841/1000000)⟩, ⟨235, true, (453497/1000000)⟩, ⟨89, true, (86191/200000)⟩, ⟨18, true, (294003/1000000)⟩, ⟨48, true, (89739/200000)⟩, ⟨48, false, (35909/50000)⟩, ⟨45, false, (678051/1000000)⟩, ⟨45, true, (81409/200000)⟩, ⟨39, true, (52723/125000)⟩, ⟨36, false, (267673/1000000)⟩, ⟨34, true, (119367/250000)⟩, ⟨29, true, (142227/500000)⟩, ⟨25, true, (376267/1000000)⟩, ⟨24, true, (336229/1000000)⟩, ⟨235, false, (375227/500000)⟩, ⟨25, false, (674871/1000000)⟩, ⟨59, true, (34661/250000)⟩, ⟨689, true, (239501/1000000)⟩, ⟨268, true, (17337/125000)⟩, ⟨168, true, (108003/1000000)⟩, ⟨147, true, (118653/1000000)⟩, ⟨259, true, (294849/1000000)⟩, ⟨47, true, (178877/1000000)⟩, ⟨146, true, (199753/1000000)⟩, ⟨347, true, (35601/250000)⟩, ⟨369, true, (23033/100000)⟩, ⟨346, true, (72867/250000)⟩, ⟨189, true, (229469/1000000)⟩, ⟨256, true, (140827/1000000)⟩, ⟨246, true, (150229/1000000)⟩, ⟨69, true, (49227/500000)⟩, ⟨148, true, (134959/500000)⟩, ⟨358, true, (1623/15625)⟩, ⟨139, true, (31293/125000)⟩, ⟨57, true, (2112/15625)⟩, ⟨138, true, (27519/250000)⟩, ⟨38, true, (10053/100000)⟩, ⟨15, true, (24511/200000)⟩, ⟨568, true, (468607/1000000)⟩, ⟨356, true, (93061/200000)⟩, ⟨129, true, (164641/500000)⟩, ⟨58, true, (709743/1000000)⟩, ⟨35, true, (709743/1000000)⟩, ⟨678, true, (137919/500000)⟩, ⟨367, true, (34067/125000)⟩, ⟨78, true, (94837/200000)⟩, ⟨67, true, (25781/250000)⟩, ⟨37, true, (29699/62500)⟩, ⟨78, false, (314619/500000)⟩, ⟨37, false, (647189/1000000)⟩, ⟨26, false, (26713/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 63, 68, 69, 70, 72, 75, 76, 77, 81, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [78, 88, 46, 59, 16, 89, 85], ⟨478, true, (130787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [78, 88, 99, 101, 35, 37, 33], ⟨467, true, (32639/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [63, 58, 60, 102, 50, 62], ⟨68, false, (12399/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [20, 3, 99, 102, 22, 56], ⟨56, true, (144617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [21, 4, 100, 103, 82, 7, 48], ⟨356, false, (618907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [22, 5, 101, 104, 54, 11, 10], ⟨156, true, (194759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [23, 6, 102, 105, 81, 91], ⟨568, false, (637251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 57, 103, 3, 110, 20, 102], ⟨236, true, (65631/500000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (65631/500000)⟩, ⟨568, false, (637251/1000000)⟩, ⟨156, true, (194759/1000000)⟩, ⟨356, false, (618907/1000000)⟩, ⟨56, true, (144617/1000000)⟩, ⟨68, false, (12399/50000)⟩, ⟨467, true, (32639/250000)⟩, ⟨478, true, (130787/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 89, 65, 54, 111, 21, 103], ⟨237, true, (288089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [69, 64, 105, 67, 36, 102, 19], ⟨256, false, (5812/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [36, 98, 103, 1, 33, 30, 38], ⟨79, true, (191801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [37, 99, 104, 2, 22, 19], ⟨157, true, (120029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [38, 100, 105, 3, 64, 57, 94], ⟨179, true, (7089/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [85, 7, 105, 53, 108, 57, 60], ⟨368, true, (9711/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [9, 15, 70, 102, 78, 41, 76], ⟨27, false, (107341/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [10, 16, 71, 103, 93, 36], ⟨37, false, (20079/31250)⟩⟩]
def state48 : List Endpoint := [⟨37, false, (20079/31250)⟩, ⟨27, false, (107341/200000)⟩, ⟨368, true, (9711/100000)⟩, ⟨179, true, (7089/50000)⟩, ⟨157, true, (120029/1000000)⟩, ⟨79, true, (191801/1000000)⟩, ⟨256, false, (5812/15625)⟩, ⟨237, true, (288089/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [11, 17, 72, 104, 38, 34, 115], ⟨47, false, (187663/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 18, 73, 105, 71, 13], ⟨57, true, (68253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 19, 74, 106, 66, 93, 15], ⟨78, false, (623867/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [14, 20, 75, 107, 109, 87, 54], ⟨147, false, (285931/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [15, 21, 76, 108, 67, 86, 51], ⟨178, false, (266987/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 6,8, true⟩, [16, 22, 77, 109, 7, 14], ⟨678, false, (211369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [90, 10, 54, 108, 111, 66, 69], ⟨378, true, (98119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [90, 103, 106, 109, 48, 47, 46], ⟨27, true, (2509/8000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (2509/8000)⟩, ⟨378, true, (98119/1000000)⟩, ⟨678, false, (211369/500000)⟩, ⟨178, false, (266987/500000)⟩, ⟨147, false, (285931/1000000)⟩, ⟨78, false, (623867/1000000)⟩, ⟨57, true, (68253/500000)⟩, ⟨47, false, (187663/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [91, 104, 107, 110, 46, 78, 44], ⟨37, true, (491599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [92, 105, 108, 111, 124, 21, 67], ⟨67, true, (52297/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [93, 106, 109, 112, 42, 79, 40], ⟨78, true, (245599/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [94, 107, 110, 113, 68, 67, 118], ⟨267, true, (114343/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [95, 108, 111, 114, 118, 36, 73], ⟨137, true, (69739/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [96, 109, 112, 115, 67, 80, 66], ⟨367, true, (36311/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [97, 110, 113, 116, 65, 24, 32], ⟨167, true, (166431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [98, 111, 114, 117, 74, 36, 70], ⟨178, true, (286933/1000000)⟩⟩]
def state50 : List Endpoint := [⟨178, true, (286933/1000000)⟩, ⟨167, true, (166431/1000000)⟩, ⟨367, true, (36311/125000)⟩, ⟨137, true, (69739/200000)⟩, ⟨267, true, (114343/1000000)⟩, ⟨78, true, (245599/500000)⟩, ⟨67, true, (52297/500000)⟩, ⟨37, true, (491599/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨178, true, (286933/1000000)⟩, ⟨167, true, (166431/1000000)⟩, ⟨367, true, (36311/125000)⟩, ⟨137, true, (69739/200000)⟩, ⟨267, true, (114343/1000000)⟩, ⟨78, true, (245599/500000)⟩, ⟨67, true, (52297/500000)⟩, ⟨37, true, (491599/1000000)⟩, ⟨27, true, (2509/8000)⟩, ⟨378, true, (98119/1000000)⟩, ⟨678, false, (211369/500000)⟩, ⟨178, false, (266987/500000)⟩, ⟨147, false, (285931/1000000)⟩, ⟨78, false, (623867/1000000)⟩, ⟨57, true, (68253/500000)⟩, ⟨47, false, (187663/500000)⟩, ⟨37, false, (20079/31250)⟩, ⟨27, false, (107341/200000)⟩, ⟨368, true, (9711/100000)⟩, ⟨179, true, (7089/50000)⟩, ⟨157, true, (120029/1000000)⟩, ⟨79, true, (191801/1000000)⟩, ⟨256, false, (5812/15625)⟩, ⟨237, true, (288089/1000000)⟩, ⟨236, true, (65631/500000)⟩, ⟨568, false, (637251/1000000)⟩, ⟨156, true, (194759/1000000)⟩, ⟨356, false, (618907/1000000)⟩, ⟨56, true, (144617/1000000)⟩, ⟨467, true, (32639/250000)⟩, ⟨478, true, (130787/1000000)⟩, ⟨468, true, (14103/50000)⟩, ⟨567, true, (50043/500000)⟩, ⟨169, true, (29067/200000)⟩, ⟨345, true, (126167/1000000)⟩, ⟨589, true, (366671/1000000)⟩, ⟨359, true, (379183/1000000)⟩, ⟨128, true, (339699/1000000)⟩, ⟨245, true, (353841/1000000)⟩, ⟨89, true, (86191/200000)⟩, ⟨18, true, (294003/1000000)⟩, ⟨48, false, (35909/50000)⟩, ⟨45, false, (678051/1000000)⟩, ⟨34, true, (119367/250000)⟩, ⟨24, true, (336229/1000000)⟩, ⟨235, false, (375227/500000)⟩, ⟨59, true, (34661/250000)⟩, ⟨689, true, (239501/1000000)⟩, ⟨268, true, (17337/125000)⟩, ⟨259, true, (294849/1000000)⟩, ⟨47, true, (178877/1000000)⟩, ⟨256, true, (140827/1000000)⟩, ⟨358, true, (1623/15625)⟩, ⟨38, true, (10053/100000)⟩, ⟨568, true, (468607/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 41, 44, 46, 47, 49, 50, 54, 57, 58, 60, 61, 62, 65, 66, 72, 76, 80, 82, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 72, 75, 78, 31, 54, 47], ⟨678, true, (294693/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [26, 0, 74, 33, 28, 53], ⟨357, false, (219179/1000000)⟩⟩, ⟨.polynomial 69, [95, 30, 53], ⟨25, true, (94611/250000)⟩⟩, ⟨.polynomial 123, [10, 17, 83], ⟨35, true, (144221/200000)⟩⟩, ⟨.polynomial 72, [54, 18, 82], ⟨45, true, (408383/1000000)⟩⟩, ⟨.polynomial 73, [96, 93, 36], ⟨48, true, (23403/50000)⟩⟩, ⟨.polynomial 124, [20, 11, 79], ⟨58, true, (11261/15625)⟩⟩, ⟨.polynomial 74, [13, 95, 6], ⟨78, true, (492287/1000000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (492287/1000000)⟩, ⟨58, true, (11261/15625)⟩, ⟨48, true, (23403/50000)⟩, ⟨45, true, (408383/1000000)⟩, ⟨35, true, (144221/200000)⟩, ⟨25, true, (94611/250000)⟩, ⟨357, false, (219179/1000000)⟩, ⟨678, true, (294693/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 104, [31, 93, 88], ⟨235, true, (474089/1000000)⟩⟩, ⟨.polynomial 75, [33, 93, 88], ⟨123, true, (158631/500000)⟩⟩, ⟨.polynomial 77, [61, 94, 36], ⟨125, true, (214293/500000)⟩⟩, ⟨.polynomial 78, [95, 94, 44], ⟨129, true, (66267/200000)⟩⟩, ⟨.polynomial 79, [92, 15, 32], ⟨135, true, (140431/250000)⟩⟩, ⟨.polynomial 105, [93, 15, 45], ⟨356, true, (241787/500000)⟩⟩, ⟨.polynomial 106, [92, 43, 46], ⟨456, true, (161821/500000)⟩⟩, ⟨.polynomial 80, [35, 88, 15], ⟨158, true, (249981/500000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (249981/500000)⟩, ⟨456, true, (161821/500000)⟩, ⟨356, true, (241787/500000)⟩, ⟨135, true, (140431/250000)⟩, ⟨129, true, (66267/200000)⟩, ⟨125, true, (214293/500000)⟩, ⟨123, true, (158631/500000)⟩, ⟨235, true, (474089/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [48, 89, 15], ⟨568, true, (487779/1000000)⟩⟩, ⟨.polynomial 125, [111, 9, 25, 70, 33], ⟨28, true, (120323/1000000)⟩⟩, ⟨.polynomial 2, [14, 107, 110, 64, 86], ⟨15, true, (6307/50000)⟩⟩, ⟨.polynomial 126, [15, 107, 72, 47, 86], ⟨36, true, (11641/125000)⟩⟩, ⟨.polynomial 4, [15, 108, 111, 13, 61], ⟨56, true, (146209/1000000)⟩⟩, ⟨.polynomial 5, [115, 73, 17, 108, 66], ⟨38, true, (20447/200000)⟩⟩, ⟨.polynomial 113, [12, 74, 109, 9, 67], ⟨138, true, (28381/250000)⟩⟩, ⟨.polynomial 107, [19, 55, 2, 103, 50], ⟨57, true, (69291/500000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (69291/500000)⟩, ⟨138, true, (28381/250000)⟩, ⟨38, true, (20447/200000)⟩, ⟨56, true, (146209/1000000)⟩, ⟨36, true, (11641/125000)⟩, ⟨15, true, (6307/50000)⟩, ⟨28, true, (120323/1000000)⟩, ⟨568, true, (487779/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 127, [0, 76, 17, 104, 94], ⟨578, true, (93007/1000000)⟩⟩, ⟨.polynomial 83, [14, 105, 110, 12, 70], ⟨157, true, (30681/250000)⟩⟩, ⟨.polynomial 21, [63, 100, 14, 10, 90], ⟨189, true, (118667/500000)⟩⟩, ⟨.polynomial 128, [19, 102, 48, 57, 42], ⟨789, true, (11801/62500)⟩⟩, ⟨.polynomial 129, [34, 3, 20, 60, 38], ⟨57, true, (34891/250000)⟩⟩, ⟨.polynomial 22, [7, 106, 22, 110, 70], ⟨358, true, (21313/200000)⟩⟩, ⟨.polynomial 85, [24, 14, 70, 107, 97], ⟨148, true, (298273/1000000)⟩⟩, ⟨.polynomial 130, [3, 121, 4, 37, 50, 119, 42], ⟨69, true, (104067/1000000)⟩⟩]
def state54 : List Endpoint := [⟨69, true, (104067/1000000)⟩, ⟨148, true, (298273/1000000)⟩, ⟨358, true, (21313/200000)⟩, ⟨57, true, (34891/250000)⟩, ⟨789, true, (11801/62500)⟩, ⟨189, true, (118667/500000)⟩, ⟨157, true, (30681/250000)⟩, ⟨578, true, (93007/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 109, [70, 120, 17, 14, 83, 26, 99], ⟨246, true, (19653/125000)⟩⟩, ⟨.polynomial 110, [4, 120, 8, 127, 25, 24, 100], ⟨237, true, (1819/6250)⟩⟩, ⟨.polynomial 114, [21, 117, 108, 58, 70, 118, 56], ⟨139, true, (53613/200000)⟩⟩, ⟨.polynomial 114, [22, 118, 109, 59, 71, 119, 96], ⟨256, true, (144509/1000000)⟩⟩, ⟨.polynomial 88, [20, 119, 71, 120, 110, 84, 58], ⟨189, true, (251353/1000000)⟩⟩, ⟨.polynomial 89, [81, 117, 87, 28, 45, 71, 107], ⟨247, true, (177791/1000000)⟩⟩, ⟨.polynomial 91, [33, 56, 115, 18, 32, 24, 105], ⟨346, true, (313459/1000000)⟩⟩, ⟨.polynomial 92, [113, 63, 27, 25, 88, 118, 103], ⟨369, true, (240471/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (240471/1000000)⟩, ⟨346, true, (313459/1000000)⟩, ⟨247, true, (177791/1000000)⟩, ⟨189, true, (251353/1000000)⟩, ⟨256, true, (144509/1000000)⟩, ⟨139, true, (53613/200000)⟩, ⟨237, true, (1819/6250)⟩, ⟨246, true, (19653/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨369, true, (240471/1000000)⟩, ⟨346, true, (313459/1000000)⟩, ⟨247, true, (177791/1000000)⟩, ⟨189, true, (251353/1000000)⟩, ⟨256, true, (144509/1000000)⟩, ⟨139, true, (53613/200000)⟩, ⟨237, true, (1819/6250)⟩, ⟨246, true, (19653/125000)⟩, ⟨69, true, (104067/1000000)⟩, ⟨148, true, (298273/1000000)⟩, ⟨358, true, (21313/200000)⟩, ⟨57, true, (34891/250000)⟩, ⟨789, true, (11801/62500)⟩, ⟨157, true, (30681/250000)⟩, ⟨578, true, (93007/1000000)⟩, ⟨138, true, (28381/250000)⟩, ⟨38, true, (20447/200000)⟩, ⟨56, true, (146209/1000000)⟩, ⟨36, true, (11641/125000)⟩, ⟨15, true, (6307/50000)⟩, ⟨568, true, (487779/1000000)⟩, ⟨456, true, (161821/500000)⟩, ⟨356, true, (241787/500000)⟩, ⟨135, true, (140431/250000)⟩, ⟨129, true, (66267/200000)⟩, ⟨125, true, (214293/500000)⟩, ⟨235, true, (474089/1000000)⟩, ⟨78, true, (492287/1000000)⟩, ⟨58, true, (11261/15625)⟩, ⟨48, true, (23403/50000)⟩, ⟨45, true, (408383/1000000)⟩, ⟨35, true, (144221/200000)⟩, ⟨25, true, (94611/250000)⟩, ⟨357, false, (219179/1000000)⟩, ⟨678, true, (294693/1000000)⟩, ⟨178, true, (286933/1000000)⟩, ⟨167, true, (166431/1000000)⟩, ⟨367, true, (36311/125000)⟩, ⟨137, true, (69739/200000)⟩, ⟨267, true, (114343/1000000)⟩, ⟨67, true, (52297/500000)⟩, ⟨37, true, (491599/1000000)⟩, ⟨378, true, (98119/1000000)⟩, ⟨178, false, (266987/500000)⟩, ⟨147, false, (285931/1000000)⟩, ⟨78, false, (623867/1000000)⟩, ⟨37, false, (20079/31250)⟩, ⟨27, false, (107341/200000)⟩, ⟨368, true, (9711/100000)⟩, ⟨179, true, (7089/50000)⟩, ⟨79, true, (191801/1000000)⟩, ⟨156, true, (194759/1000000)⟩, ⟨478, true, (130787/1000000)⟩, ⟨567, true, (50043/500000)⟩, ⟨345, true, (126167/1000000)⟩, ⟨89, true, (86191/200000)⟩, ⟨45, false, (678051/1000000)⟩, ⟨34, true, (119367/250000)⟩, ⟨59, true, (34661/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 51, 52, 53, 56, 57, 58, 59, 61, 66, 70, 72, 74, 79, 82, 83, 86, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 93, [30, 42, 79, 41, 29, 82, 70], ⟨347, true, (29517/200000)⟩⟩, ⟨.polynomial 36, [24, 94, 20, 2, 95, 22, 74], ⟨146, true, (207987/1000000)⟩⟩, ⟨.polynomial 37, [30, 79, 57, 82, 60, 54, 63], ⟨47, true, (92291/500000)⟩⟩, ⟨.polynomial 94, [28, 80, 79, 5, 27, 83, 47], ⟨259, true, (304993/1000000)⟩⟩, ⟨.polynomial 115, [27, 81, 80, 3, 9, 84, 69], ⟨147, true, (123921/1000000)⟩⟩, ⟨.polynomial 95, [27, 34, 22, 88, 23, 84, 78], ⟨468, true, (141989/500000)⟩⟩, ⟨.polynomial 131, [48, 98, 33, 87, 22, 42, 52], ⟨168, true, (111937/1000000)⟩⟩, ⟨.polynomial 111, [103, 27, 33, 97, 39, 55, 80], ⟨268, true, (36041/250000)⟩⟩]
def state56 : List Endpoint := [⟨268, true, (36041/250000)⟩, ⟨168, true, (111937/1000000)⟩, ⟨468, true, (141989/500000)⟩, ⟨147, true, (123921/1000000)⟩, ⟨259, true, (304993/1000000)⟩, ⟨47, true, (92291/500000)⟩, ⟨146, true, (207987/1000000)⟩, ⟨347, true, (29517/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 97, [84, 0, 32, 28, 4, 1, 75], ⟨689, true, (10067/40000)⟩⟩, ⟨.polynomial 98, [105, 23, 35, 36, 41, 51, 82], ⟨278, true, (318899/1000000)⟩⟩, ⟨.polynomial 117, [29, 22, 86, 37, 101, 24, 53], ⟨59, true, (146541/1000000)⟩⟩, ⟨.polynomial 42, [68, 86, 65, 61, 42, 88, 67], ⟨379, true, (100041/500000)⟩⟩, ⟨.polynomial 44, [91, 62, 40, 89, 41, 87, 68], ⟨789, true, (37871/200000)⟩⟩, ⟨.polynomial 118, [73, 86, 39], ⟨25, false, (650329/1000000)⟩⟩, ⟨.polynomial 118, [74, 46, 87], ⟨235, false, (372987/500000)⟩⟩, ⟨.polynomial 99, [110, 108, 22], ⟨24, true, (42903/125000)⟩⟩]
def state57 : List Endpoint := [⟨24, true, (42903/125000)⟩, ⟨235, false, (372987/500000)⟩, ⟨25, false, (650329/1000000)⟩, ⟨789, true, (37871/200000)⟩, ⟨379, true, (100041/500000)⟩, ⟨59, true, (146541/1000000)⟩, ⟨278, true, (318899/1000000)⟩, ⟨689, true, (10067/40000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [111, 33, 20], ⟨25, true, (191859/500000)⟩⟩, ⟨.polynomial 112, [112, 25, 102], ⟨29, true, (290067/1000000)⟩⟩, ⟨.polynomial 47, [36, 111, 19], ⟨34, true, (499587/1000000)⟩⟩, ⟨.polynomial 119, [92, 36, 41], ⟨36, false, (49127/200000)⟩⟩, ⟨.polynomial 48, [61, 31, 102], ⟨35, true, (724163/1000000)⟩⟩, ⟨.polynomial 50, [39, 29, 21], ⟨39, true, (218833/500000)⟩⟩, ⟨.polynomial 51, [19, 33, 102], ⟨45, true, (208573/500000)⟩⟩, ⟨.polynomial 100, [52, 93, 82], ⟨45, false, (131433/200000)⟩⟩]
def state58 : List Endpoint := [⟨45, false, (131433/200000)⟩, ⟨45, true, (208573/500000)⟩, ⟨39, true, (218833/500000)⟩, ⟨35, true, (724163/1000000)⟩, ⟨36, false, (49127/200000)⟩, ⟨34, true, (499587/1000000)⟩, ⟨29, true, (290067/1000000)⟩, ⟨25, true, (191859/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 100, [1, 94, 83], ⟨48, false, (708079/1000000)⟩⟩, ⟨.polynomial 52, [118, 115, 19], ⟨48, true, (234989/500000)⟩⟩, ⟨.polynomial 132, [43, 116, 46], ⟨58, true, (181747/250000)⟩⟩, ⟨.polynomial 53, [119, 117, 20], ⟨18, true, (297937/1000000)⟩⟩, ⟨.polynomial 101, [118, 36, 19], ⟨89, true, (224371/500000)⟩⟩, ⟨.polynomial 54, [35, 116, 111], ⟨235, true, (5963/12500)⟩⟩, ⟨.polynomial 55, [32, 117, 110], ⟨245, true, (363791/1000000)⟩⟩, ⟨.polynomial 102, [35, 117, 82], ⟨125, true, (108067/250000)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (108067/250000)⟩, ⟨245, true, (363791/1000000)⟩, ⟨235, true, (5963/12500)⟩, ⟨89, true, (224371/500000)⟩, ⟨18, true, (297937/1000000)⟩, ⟨58, true, (181747/250000)⟩, ⟨48, true, (234989/500000)⟩, ⟨48, false, (708079/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 56, [119, 22, 46], ⟨258, true, (252453/500000)⟩⟩, ⟨.polynomial 120, [119, 25, 26], ⟨128, true, (349101/1000000)⟩⟩, ⟨.polynomial 103, [116, 72, 47], ⟨135, true, (564419/1000000)⟩⟩, ⟨.polynomial 57, [117, 23, 110], ⟨359, true, (193041/500000)⟩⟩, ⟨.polynomial 58, [116, 31, 49], ⟨145, true, (67929/200000)⟩⟩, ⟨.polynomial 59, [50, 51, 72], ⟨158, true, (62833/125000)⟩⟩, ⟨.polynomial 133, [91, 52, 72], ⟨568, true, (243893/500000)⟩⟩, ⟨.polynomial 60, [53, 114, 26], ⟨589, true, (187681/500000)⟩⟩]
def state60 : List Endpoint := [⟨589, true, (187681/500000)⟩, ⟨568, true, (243893/500000)⟩, ⟨158, true, (62833/125000)⟩, ⟨145, true, (67929/200000)⟩, ⟨359, true, (193041/500000)⟩, ⟨135, true, (564419/1000000)⟩, ⟨128, true, (349101/1000000)⟩, ⟨258, true, (252453/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨589, true, (187681/500000)⟩, ⟨568, true, (243893/500000)⟩, ⟨158, true, (62833/125000)⟩, ⟨145, true, (67929/200000)⟩, ⟨359, true, (193041/500000)⟩, ⟨135, true, (564419/1000000)⟩, ⟨128, true, (349101/1000000)⟩, ⟨258, true, (252453/500000)⟩, ⟨125, true, (108067/250000)⟩, ⟨245, true, (363791/1000000)⟩, ⟨235, true, (5963/12500)⟩, ⟨89, true, (224371/500000)⟩, ⟨18, true, (297937/1000000)⟩, ⟨58, true, (181747/250000)⟩, ⟨48, true, (234989/500000)⟩, ⟨48, false, (708079/1000000)⟩, ⟨45, false, (131433/200000)⟩, ⟨45, true, (208573/500000)⟩, ⟨39, true, (218833/500000)⟩, ⟨35, true, (724163/1000000)⟩, ⟨36, false, (49127/200000)⟩, ⟨34, true, (499587/1000000)⟩, ⟨29, true, (290067/1000000)⟩, ⟨25, true, (191859/500000)⟩, ⟨24, true, (42903/125000)⟩, ⟨235, false, (372987/500000)⟩, ⟨25, false, (650329/1000000)⟩, ⟨789, true, (37871/200000)⟩, ⟨59, true, (146541/1000000)⟩, ⟨689, true, (10067/40000)⟩, ⟨268, true, (36041/250000)⟩, ⟨168, true, (111937/1000000)⟩, ⟨147, true, (123921/1000000)⟩, ⟨259, true, (304993/1000000)⟩, ⟨47, true, (92291/500000)⟩, ⟨146, true, (207987/1000000)⟩, ⟨347, true, (29517/200000)⟩, ⟨369, true, (240471/1000000)⟩, ⟨346, true, (313459/1000000)⟩, ⟨247, true, (177791/1000000)⟩, ⟨189, true, (251353/1000000)⟩, ⟨256, true, (144509/1000000)⟩, ⟨139, true, (53613/200000)⟩, ⟨246, true, (19653/125000)⟩, ⟨69, true, (104067/1000000)⟩, ⟨148, true, (298273/1000000)⟩, ⟨358, true, (21313/200000)⟩, ⟨57, true, (34891/250000)⟩, ⟨138, true, (28381/250000)⟩, ⟨38, true, (20447/200000)⟩, ⟨56, true, (146209/1000000)⟩, ⟨36, true, (11641/125000)⟩, ⟨15, true, (6307/50000)⟩, ⟨356, true, (241787/500000)⟩, ⟨129, true, (66267/200000)⟩, ⟨78, true, (492287/1000000)⟩, ⟨357, false, (219179/1000000)⟩, ⟨678, true, (294693/1000000)⟩, ⟨367, true, (36311/125000)⟩, ⟨267, true, (114343/1000000)⟩, ⟨67, true, (52297/500000)⟩, ⟨37, true, (491599/1000000)⟩, ⟨78, false, (623867/1000000)⟩, ⟨37, false, (20079/31250)⟩, ⟨27, false, (107341/200000)⟩, ⟨179, true, (7089/50000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨13, false, (328036195251/500000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 62, 64, 67, 73, 74, 77, 79, 80, 81, 85, 86, 87, 89, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [64, 59, 60, 101, 98, 54, 65], ⟨169, true, (147899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 93, 45, 102, 48, 95, 83], ⟨567, true, (4033/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 55, 52, 53, 16, 92, 88], ⟨468, true, (301239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [83, 92, 50, 64, 70, 29], ⟨27, false, (25863/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [84, 93, 51, 65, 18, 94, 90], ⟨478, true, (16631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 94, 52, 66, 18, 51], ⟨578, true, (4711/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [85, 94, 105, 57, 40, 42, 38], ⟨467, true, (67937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [70, 65, 67, 58, 56, 69], ⟨68, false, (111809/500000)⟩⟩]
def state61 : List Endpoint := [⟨68, false, (111809/500000)⟩, ⟨467, true, (67937/500000)⟩, ⟨578, true, (4711/50000)⟩, ⟨478, true, (16631/125000)⟩, ⟨27, false, (25863/50000)⟩, ⟨468, true, (301239/1000000)⟩, ⟨567, true, (4033/40000)⟩, ⟨169, true, (147899/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [23, 5, 105, 108, 25, 21], ⟨56, true, (2348/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [24, 6, 106, 109, 61, 12, 11], ⟨156, true, (40727/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [25, 7, 107, 110, 38, 95, 10], ⟨569, true, (193991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [88, 12, 108, 2, 30, 60], ⟨36, true, (94393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [89, 13, 109, 3, 114, 22, 108], ⟨236, true, (418/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [90, 14, 110, 4, 90], ⟨568, false, (632953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [91, 8, 69, 61, 116, 24, 110], ⟨237, true, (77191/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [77, 72, 112, 75, 41, 109, 22], ⟨256, false, (345841/1000000)⟩⟩]
def state62 : List Endpoint := [⟨256, false, (345841/1000000)⟩, ⟨237, true, (77191/250000)⟩, ⟨568, false, (632953/1000000)⟩, ⟨236, true, (418/3125)⟩, ⟨36, true, (94393/1000000)⟩, ⟨569, true, (193991/1000000)⟩, ⟨156, true, (40727/200000)⟩, ⟨56, true, (2348/15625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [78, 73, 113, 76, 96, 72, 62], ⟨356, false, (612959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [42, 106, 111, 2, 39, 35, 45], ⟨79, true, (25091/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [43, 107, 112, 3, 26, 23], ⟨157, true, (3883/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [44, 108, 113, 4, 73, 61, 102], ⟨179, true, (72269/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [94, 10, 113, 61, 116, 66, 68], ⟨368, true, (49043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 19, 79, 110, 101, 41], ⟨37, false, (635869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [5, 20, 80, 111, 43, 38, 122], ⟨47, false, (14123/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 21, 81, 112, 42, 14], ⟨57, true, (35479/250000)⟩⟩]
def state63 : List Endpoint := [⟨57, true, (35479/250000)⟩, ⟨47, false, (14123/40000)⟩, ⟨37, false, (635869/1000000)⟩, ⟨368, true, (49043/500000)⟩, ⟨179, true, (72269/500000)⟩, ⟨157, true, (3883/31250)⟩, ⟨79, true, (25091/125000)⟩, ⟨356, false, (612959/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 22, 82, 113, 73, 101, 16], ⟨78, false, (77033/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [8, 23, 83, 114, 8], ⟨367, false, (209567/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [9, 24, 84, 115, 117, 97, 61], ⟨147, false, (70199/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [10, 25, 85, 116, 75, 96, 58], ⟨178, false, (528853/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [99, 9, 60, 115, 118, 74, 76], ⟨378, true, (19877/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [99, 111, 113, 116, 53, 52, 51], ⟨27, true, (79973/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [100, 112, 114, 117, 51, 49, 48], ⟨37, true, (508451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [101, 113, 115, 118, 131, 22, 75], ⟨67, true, (106883/1000000)⟩⟩]
def state64 : List Endpoint := [⟨67, true, (106883/1000000)⟩, ⟨37, true, (508451/1000000)⟩, ⟨27, true, (79973/250000)⟩, ⟨378, true, (19877/200000)⟩, ⟨178, false, (528853/1000000)⟩, ⟨147, false, (70199/250000)⟩, ⟨367, false, (209567/500000)⟩, ⟨78, false, (77033/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨67, true, (106883/1000000)⟩, ⟨37, true, (508451/1000000)⟩, ⟨27, true, (79973/250000)⟩, ⟨378, true, (19877/200000)⟩, ⟨178, false, (528853/1000000)⟩, ⟨147, false, (70199/250000)⟩, ⟨367, false, (209567/500000)⟩, ⟨78, false, (77033/125000)⟩, ⟨57, true, (35479/250000)⟩, ⟨47, false, (14123/40000)⟩, ⟨37, false, (635869/1000000)⟩, ⟨368, true, (49043/500000)⟩, ⟨179, true, (72269/500000)⟩, ⟨157, true, (3883/31250)⟩, ⟨79, true, (25091/125000)⟩, ⟨356, false, (612959/1000000)⟩, ⟨256, false, (345841/1000000)⟩, ⟨237, true, (77191/250000)⟩, ⟨568, false, (632953/1000000)⟩, ⟨236, true, (418/3125)⟩, ⟨36, true, (94393/1000000)⟩, ⟨569, true, (193991/1000000)⟩, ⟨156, true, (40727/200000)⟩, ⟨56, true, (2348/15625)⟩, ⟨467, true, (67937/500000)⟩, ⟨578, true, (4711/50000)⟩, ⟨478, true, (16631/125000)⟩, ⟨27, false, (25863/50000)⟩, ⟨468, true, (301239/1000000)⟩, ⟨567, true, (4033/40000)⟩, ⟨169, true, (147899/1000000)⟩, ⟨568, true, (243893/500000)⟩, ⟨158, true, (62833/125000)⟩, ⟨359, true, (193041/500000)⟩, ⟨135, true, (564419/1000000)⟩, ⟨128, true, (349101/1000000)⟩, ⟨125, true, (108067/250000)⟩, ⟨245, true, (363791/1000000)⟩, ⟨89, true, (224371/500000)⟩, ⟨18, true, (297937/1000000)⟩, ⟨58, true, (181747/250000)⟩, ⟨48, true, (234989/500000)⟩, ⟨48, false, (708079/1000000)⟩, ⟨24, true, (42903/125000)⟩, ⟨235, false, (372987/500000)⟩, ⟨789, true, (37871/200000)⟩, ⟨59, true, (146541/1000000)⟩, ⟨689, true, (10067/40000)⟩, ⟨268, true, (36041/250000)⟩, ⟨147, true, (123921/1000000)⟩, ⟨259, true, (304993/1000000)⟩, ⟨47, true, (92291/500000)⟩, ⟨146, true, (207987/1000000)⟩, ⟨347, true, (29517/200000)⟩, ⟨369, true, (240471/1000000)⟩, ⟨346, true, (313459/1000000)⟩, ⟨247, true, (177791/1000000)⟩, ⟨189, true, (251353/1000000)⟩, ⟨256, true, (144509/1000000)⟩, ⟨139, true, (53613/200000)⟩, ⟨246, true, (19653/125000)⟩, ⟨148, true, (298273/1000000)⟩, ⟨358, true, (21313/200000)⟩, ⟨38, true, (20447/200000)⟩, ⟨356, true, (241787/500000)⟩, ⟨129, true, (66267/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (14838813009/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 85, 86, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [70, 81, 83, 86, 41, 40, 38], ⟨78, true, (101917/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [71, 82, 84, 87, 95, 37, 66], ⟨127, true, (76199/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [72, 83, 85, 88, 62, 60, 93], ⟨267, true, (3641/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [73, 84, 86, 89, 93, 37, 62], ⟨137, true, (362771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [74, 85, 87, 90, 59, 68, 58], ⟨367, true, (19043/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [75, 86, 88, 91, 57, 27, 35], ⟨167, true, (17143/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [76, 87, 89, 92, 67, 38, 63], ⟨178, true, (155971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [77, 88, 90, 93, 35, 38, 54], ⟨678, true, (309713/1000000)⟩⟩]
def state65 : List Endpoint := [⟨678, true, (309713/1000000)⟩, ⟨178, true, (155971/500000)⟩, ⟨167, true, (17143/100000)⟩, ⟨367, true, (19043/62500)⟩, ⟨137, true, (362771/1000000)⟩, ⟨267, true, (3641/31250)⟩, ⟨127, true, (76199/200000)⟩, ⟨78, true, (101917/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [26, 0, 33, 37, 23, 70], ⟨357, false, (39683/200000)⟩⟩, ⟨.polynomial 69, [109, 32, 67], ⟨25, true, (387781/1000000)⟩⟩, ⟨.polynomial 123, [11, 18, 98], ⟨35, true, (743367/1000000)⟩⟩, ⟨.polynomial 134, [31, 109, 98], ⟨13, true, (280393/1000000)⟩⟩, ⟨.polynomial 72, [63, 20, 98], ⟨45, true, (209749/500000)⟩⟩, ⟨.polynomial 73, [112, 109, 41], ⟨48, true, (487239/1000000)⟩⟩, ⟨.polynomial 124, [22, 13, 39], ⟨58, true, (745721/1000000)⟩⟩, ⟨.polynomial 74, [15, 111, 7], ⟨78, true, (127399/250000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (127399/250000)⟩, ⟨58, true, (745721/1000000)⟩, ⟨48, true, (487239/1000000)⟩, ⟨45, true, (209749/500000)⟩, ⟨13, true, (280393/1000000)⟩, ⟨35, true, (743367/1000000)⟩, ⟨25, true, (387781/1000000)⟩, ⟨357, false, (39683/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [23, 16, 112], ⟨678, false, (416381/1000000)⟩⟩, ⟨.polynomial 104, [34, 110, 105], ⟨235, true, (123691/250000)⟩⟩, ⟨.polynomial 75, [37, 110, 105], ⟨123, true, (3997/12500)⟩⟩, ⟨.polynomial 77, [77, 111, 41], ⟨125, true, (55143/125000)⟩⟩, ⟨.polynomial 78, [112, 111, 50], ⟨129, true, (333899/1000000)⟩⟩, ⟨.polynomial 79, [109, 17, 34], ⟨135, true, (580027/1000000)⟩⟩, ⟨.polynomial 105, [110, 17, 51], ⟨356, true, (498513/1000000)⟩⟩, ⟨.polynomial 135, [109, 72, 36], ⟨145, true, (341177/1000000)⟩⟩]
def state67 : List Endpoint := [⟨145, true, (341177/1000000)⟩, ⟨356, true, (498513/1000000)⟩, ⟨135, true, (580027/1000000)⟩, ⟨129, true, (333899/1000000)⟩, ⟨125, true, (55143/125000)⟩, ⟨123, true, (3997/12500)⟩, ⟨235, true, (123691/250000)⟩, ⟨678, false, (416381/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 106, [110, 48, 53], ⟨456, true, (329699/1000000)⟩⟩, ⟨.polynomial 80, [38, 50, 18], ⟨158, true, (265209/500000)⟩⟩, ⟨.polynomial 81, [55, 51, 18], ⟨568, true, (252379/500000)⟩⟩, ⟨.polynomial 136, [52, 108, 72], ⟨589, true, (15063/40000)⟩⟩, ⟨.polynomial 125, [129, 12, 30, 91, 38], ⟨28, true, (125963/1000000)⟩⟩, ⟨.polynomial 2, [18, 126, 17, 75, 107], ⟨15, true, (65741/500000)⟩⟩, ⟨.polynomial 4, [17, 126, 129, 15, 72], ⟨56, true, (153041/1000000)⟩⟩, ⟨.polynomial 5, [132, 93, 20, 126, 75], ⟨38, true, (2649/25000)⟩⟩]
def state68 : List Endpoint := [⟨38, true, (2649/25000)⟩, ⟨56, true, (153041/1000000)⟩, ⟨15, true, (65741/500000)⟩, ⟨28, true, (125963/1000000)⟩, ⟨589, true, (15063/40000)⟩, ⟨568, true, (252379/500000)⟩, ⟨158, true, (265209/500000)⟩, ⟨456, true, (329699/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 113, [13, 94, 127, 10, 76], ⟨138, true, (11799/100000)⟩⟩, ⟨.polynomial 83, [13, 121, 126, 11, 77], ⟨157, true, (31827/250000)⟩⟩, ⟨.polynomial 21, [69, 116, 13, 8, 108], ⟨189, true, (50433/200000)⟩⟩, ⟨.polynomial 137, [4, 46, 131, 12, 53], ⟨36, true, (48481/500000)⟩⟩, ⟨.polynomial 138, [37, 119, 50, 89, 45], ⟨379, true, (21783/100000)⟩⟩, ⟨.polynomial 139, [38, 66, 37, 125, 43], ⟨57, true, (73013/500000)⟩⟩, ⟨.polynomial 140, [0, 41, 22, 126, 48], ⟨578, true, (19471/200000)⟩⟩, ⟨.polynomial 128, [23, 122, 53, 65, 48], ⟨789, true, (209867/1000000)⟩⟩]
def state69 : List Endpoint := [⟨789, true, (209867/1000000)⟩, ⟨578, true, (19471/200000)⟩, ⟨57, true, (73013/500000)⟩, ⟨379, true, (21783/100000)⟩, ⟨36, true, (48481/500000)⟩, ⟨189, true, (50433/200000)⟩, ⟨157, true, (31827/250000)⟩, ⟨138, true, (11799/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨789, true, (209867/1000000)⟩, ⟨578, true, (19471/200000)⟩, ⟨379, true, (21783/100000)⟩, ⟨36, true, (48481/500000)⟩, ⟨189, true, (50433/200000)⟩, ⟨157, true, (31827/250000)⟩, ⟨138, true, (11799/100000)⟩, ⟨38, true, (2649/25000)⟩, ⟨56, true, (153041/1000000)⟩, ⟨15, true, (65741/500000)⟩, ⟨28, true, (125963/1000000)⟩, ⟨589, true, (15063/40000)⟩, ⟨568, true, (252379/500000)⟩, ⟨158, true, (265209/500000)⟩, ⟨456, true, (329699/1000000)⟩, ⟨145, true, (341177/1000000)⟩, ⟨356, true, (498513/1000000)⟩, ⟨135, true, (580027/1000000)⟩, ⟨129, true, (333899/1000000)⟩, ⟨125, true, (55143/125000)⟩, ⟨235, true, (123691/250000)⟩, ⟨678, false, (416381/1000000)⟩, ⟨78, true, (127399/250000)⟩, ⟨58, true, (745721/1000000)⟩, ⟨48, true, (487239/1000000)⟩, ⟨45, true, (209749/500000)⟩, ⟨13, true, (280393/1000000)⟩, ⟨35, true, (743367/1000000)⟩, ⟨25, true, (387781/1000000)⟩, ⟨357, false, (39683/200000)⟩, ⟨678, true, (309713/1000000)⟩, ⟨178, true, (155971/500000)⟩, ⟨167, true, (17143/100000)⟩, ⟨367, true, (19043/62500)⟩, ⟨137, true, (362771/1000000)⟩, ⟨267, true, (3641/31250)⟩, ⟨127, true, (76199/200000)⟩, ⟨67, true, (106883/1000000)⟩, ⟨37, true, (508451/1000000)⟩, ⟨27, true, (79973/250000)⟩, ⟨378, true, (19877/200000)⟩, ⟨178, false, (528853/1000000)⟩, ⟨147, false, (70199/250000)⟩, ⟨78, false, (77033/125000)⟩, ⟨37, false, (635869/1000000)⟩, ⟨368, true, (49043/500000)⟩, ⟨179, true, (72269/500000)⟩, ⟨356, false, (612959/1000000)⟩, ⟨256, false, (345841/1000000)⟩, ⟨236, true, (418/3125)⟩, ⟨569, true, (193991/1000000)⟩, ⟨478, true, (16631/125000)⟩, ⟨27, false, (25863/50000)⟩, ⟨567, true, (4033/40000)⟩, ⟨359, true, (193041/500000)⟩, ⟨245, true, (363791/1000000)⟩, ⟨89, true, (224371/500000)⟩, ⟨18, true, (297937/1000000)⟩, ⟨48, false, (708079/1000000)⟩, ⟨24, true, (42903/125000)⟩, ⟨59, true, (146541/1000000)⟩, ⟨689, true, (10067/40000)⟩, ⟨268, true, (36041/250000)⟩, ⟨259, true, (304993/1000000)⟩, ⟨47, true, (92291/500000)⟩, ⟨247, true, (177791/1000000)⟩, ⟨256, true, (144509/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨359, false, (733493/1000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 50, 51, 52, 55, 56, 59, 61, 66, 67, 69, 73, 77, 78, 79, 82, 83, 86, 87, 88, 90, 91, 96, 98, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 129, [37, 1, 22, 53, 21], ⟨57, true, (148387/1000000)⟩⟩, ⟨.polynomial 22, [8, 87, 24, 91, 59], ⟨358, true, (5593/50000)⟩⟩, ⟨.polynomial 85, [26, 15, 59, 88, 80], ⟨148, true, (326569/1000000)⟩⟩, ⟨.polynomial 141, [48, 3, 43, 64, 24], ⟨389, true, (109509/1000000)⟩⟩, ⟨.polynomial 130, [4, 102, 8, 41, 50, 100, 45], ⟨69, true, (56643/500000)⟩⟩, ⟨.polynomial 142, [91, 43, 3, 69, 95, 4, 48], ⟨345, true, (132627/1000000)⟩⟩, ⟨.polynomial 109, [61, 102, 20, 16, 72, 30, 84], ⟨246, true, (41591/250000)⟩⟩, ⟨.polynomial 110, [6, 102, 8, 108, 29, 27, 85], ⟨237, true, (313827/1000000)⟩⟩]
def state70 : List Endpoint := [⟨237, true, (313827/1000000)⟩, ⟨246, true, (41591/250000)⟩, ⟨345, true, (132627/1000000)⟩, ⟨69, true, (56643/500000)⟩, ⟨389, true, (109509/1000000)⟩, ⟨148, true, (326569/1000000)⟩, ⟨358, true, (5593/50000)⟩, ⟨57, true, (148387/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 30, [35, 100, 62, 108, 68, 57, 87], ⟨256, true, (3717/25000)⟩⟩, ⟨.polynomial 114, [26, 101, 92, 58, 63, 102, 57], ⟨139, true, (59153/200000)⟩⟩, ⟨.polynomial 143, [25, 102, 93, 3, 95, 103, 58], ⟨149, true, (52877/250000)⟩⟩, ⟨.polynomial 88, [24, 103, 22, 104, 94, 73, 59], ⟨189, true, (141333/500000)⟩⟩, ⟨.polynomial 144, [95, 77, 1, 106, 97, 48, 84], ⟨279, true, (50701/200000)⟩⟩, ⟨.polynomial 89, [72, 102, 77, 33, 52, 7, 93], ⟨247, true, (189247/1000000)⟩⟩, ⟨.polynomial 91, [39, 59, 100, 17, 38, 30, 92], ⟨346, true, (41807/125000)⟩⟩, ⟨.polynomial 92, [98, 64, 33, 31, 78, 103, 90], ⟨369, true, (249379/1000000)⟩⟩]
def state71 : List Endpoint := [⟨369, true, (249379/1000000)⟩, ⟨346, true, (41807/125000)⟩, ⟨247, true, (189247/1000000)⟩, ⟨279, true, (50701/200000)⟩, ⟨189, true, (141333/500000)⟩, ⟨149, true, (52877/250000)⟩, ⟨139, true, (59153/200000)⟩, ⟨256, true, (3717/25000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 93, [41, 56, 102, 54, 40, 105, 94], ⟨347, true, (7663/50000)⟩⟩, ⟨.polynomial 36, [34, 116, 26, 2, 43, 31, 97], ⟨146, true, (217453/1000000)⟩⟩, ⟨.polynomial 37, [41, 102, 74, 105, 78, 69, 87], ⟨47, true, (9623/50000)⟩⟩, ⟨.polynomial 94, [38, 103, 102, 5, 37, 106, 61], ⟨259, true, (159687/500000)⟩⟩, ⟨.polynomial 115, [37, 104, 103, 3, 10, 107, 93], ⟨147, true, (65237/500000)⟩⟩, ⟨.polynomial 116, [33, 105, 82, 108, 71, 72, 90], ⟨467, true, (35431/250000)⟩⟩, ⟨.polynomial 95, [38, 46, 30, 112, 25, 108, 102], ⟨468, true, (15201/50000)⟩⟩, ⟨.polynomial 131, [63, 121, 45, 111, 30, 55, 67], ⟨168, true, (58817/500000)⟩⟩]
def state72 : List Endpoint := [⟨168, true, (58817/500000)⟩, ⟨468, true, (15201/50000)⟩, ⟨467, true, (35431/250000)⟩, ⟨147, true, (65237/500000)⟩, ⟨259, true, (159687/500000)⟩, ⟨47, true, (9623/50000)⟩, ⟨146, true, (217453/1000000)⟩, ⟨347, true, (7663/50000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨168, true, (58817/500000)⟩, ⟨468, true, (15201/50000)⟩, ⟨467, true, (35431/250000)⟩, ⟨147, true, (65237/500000)⟩, ⟨259, true, (159687/500000)⟩, ⟨47, true, (9623/50000)⟩, ⟨146, true, (217453/1000000)⟩, ⟨369, true, (249379/1000000)⟩, ⟨346, true, (41807/125000)⟩, ⟨279, true, (50701/200000)⟩, ⟨189, true, (141333/500000)⟩, ⟨139, true, (59153/200000)⟩, ⟨256, true, (3717/25000)⟩, ⟨237, true, (313827/1000000)⟩, ⟨246, true, (41591/250000)⟩, ⟨69, true, (56643/500000)⟩, ⟨389, true, (109509/1000000)⟩, ⟨148, true, (326569/1000000)⟩, ⟨358, true, (5593/50000)⟩, ⟨57, true, (148387/1000000)⟩, ⟨789, true, (209867/1000000)⟩, ⟨578, true, (19471/200000)⟩, ⟨379, true, (21783/100000)⟩, ⟨36, true, (48481/500000)⟩, ⟨157, true, (31827/250000)⟩, ⟨138, true, (11799/100000)⟩, ⟨38, true, (2649/25000)⟩, ⟨56, true, (153041/1000000)⟩, ⟨15, true, (65741/500000)⟩, ⟨568, true, (252379/500000)⟩, ⟨356, true, (498513/1000000)⟩, ⟨129, true, (333899/1000000)⟩, ⟨235, true, (123691/250000)⟩, ⟨78, true, (127399/250000)⟩, ⟨48, true, (487239/1000000)⟩, ⟨25, true, (387781/1000000)⟩, ⟨357, false, (39683/200000)⟩, ⟨678, true, (309713/1000000)⟩, ⟨178, true, (155971/500000)⟩, ⟨367, true, (19043/62500)⟩, ⟨137, true, (362771/1000000)⟩, ⟨267, true, (3641/31250)⟩, ⟨67, true, (106883/1000000)⟩, ⟨37, true, (508451/1000000)⟩, ⟨378, true, (19877/200000)⟩, ⟨178, false, (528853/1000000)⟩, ⟨78, false, (77033/125000)⟩, ⟨368, true, (49043/500000)⟩, ⟨179, true, (72269/500000)⟩, ⟨356, false, (612959/1000000)⟩, ⟨27, false, (25863/50000)⟩, ⟨567, true, (4033/40000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 40, 42, 44, 46, 48, 52, 53, 54, 55, 57, 58, 59, 61, 62, 64, 65, 67, 69, 70, 71, 76, 77, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 111, [85, 29, 32, 80, 35, 47, 64], ⟨268, true, (149633/1000000)⟩⟩, ⟨.polynomial 97, [68, 0, 32, 30, 5, 1, 60], ⟨689, true, (13237/50000)⟩⟩, ⟨.polynomial 98, [87, 23, 34, 35, 37, 46, 66], ⟨278, true, (342377/1000000)⟩⟩, ⟨.polynomial 117, [31, 23, 70, 36, 84, 24, 48], ⟨59, true, (15891/100000)⟩⟩, ⟨.polynomial 118, [57, 68, 36], ⟨25, false, (314827/500000)⟩⟩, ⟨.polynomial 118, [58, 40, 69], ⟨235, false, (736637/1000000)⟩⟩, ⟨.polynomial 99, [90, 89, 20], ⟨24, true, (88091/250000)⟩⟩, ⟨.polynomial 46, [91, 34, 19], ⟨25, true, (394721/1000000)⟩⟩]
def state73 : List Endpoint := [⟨25, true, (394721/1000000)⟩, ⟨24, true, (88091/250000)⟩, ⟨235, false, (736637/1000000)⟩, ⟨25, false, (314827/500000)⟩, ⟨59, true, (15891/100000)⟩, ⟨278, true, (342377/1000000)⟩, ⟨689, true, (13237/50000)⟩, ⟨268, true, (149633/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 112, [92, 23, 84], ⟨29, true, (149643/500000)⟩⟩, ⟨.polynomial 47, [32, 92, 17], ⟨34, true, (262209/500000)⟩⟩, ⟨.polynomial 48, [53, 29, 83], ⟨35, true, (374919/500000)⟩⟩, ⟨.polynomial 48, [75, 30, 84], ⟨37, false, (634031/1000000)⟩⟩, ⟨.polynomial 49, [0, 54, 51], ⟨36, false, (11123/50000)⟩⟩, ⟨.polynomial 49, [36, 55, 52], ⟨37, true, (508533/1000000)⟩⟩, ⟨.polynomial 50, [37, 29, 21], ⟨39, true, (459627/1000000)⟩⟩, ⟨.polynomial 51, [20, 34, 86], ⟨45, true, (433847/1000000)⟩⟩]
def state74 : List Endpoint := [⟨45, true, (433847/1000000)⟩, ⟨39, true, (459627/1000000)⟩, ⟨37, true, (508533/1000000)⟩, ⟨36, false, (11123/50000)⟩, ⟨37, false, (634031/1000000)⟩, ⟨35, true, (374919/500000)⟩, ⟨34, true, (262209/500000)⟩, ⟨29, true, (149643/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 100, [50, 78, 68], ⟨45, false, (318993/500000)⟩⟩, ⟨.polynomial 100, [1, 79, 69], ⟨48, false, (345689/500000)⟩⟩, ⟨.polynomial 52, [101, 98, 19], ⟨48, true, (24501/50000)⟩⟩, ⟨.polynomial 145, [38, 52, 40], ⟨58, true, (377669/500000)⟩⟩, ⟨.polynomial 53, [102, 100, 20], ⟨18, true, (151817/500000)⟩⟩, ⟨.polynomial 101, [101, 36, 19], ⟨89, true, (235513/500000)⟩⟩, ⟨.polynomial 54, [35, 100, 95], ⟨235, true, (499827/1000000)⟩⟩, ⟨.polynomial 56, [101, 20, 44], ⟨258, true, (133183/250000)⟩⟩]
def state75 : List Endpoint := [⟨258, true, (133183/250000)⟩, ⟨235, true, (499827/1000000)⟩, ⟨89, true, (235513/500000)⟩, ⟨18, true, (151817/500000)⟩, ⟨58, true, (377669/500000)⟩, ⟨48, true, (24501/50000)⟩, ⟨48, false, (345689/500000)⟩, ⟨45, false, (318993/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [97, 64, 48], ⟨135, true, (583079/1000000)⟩⟩, ⟨.polynomial 57, [98, 47, 91], ⟨359, true, (40383/100000)⟩⟩, ⟨.polynomial 58, [97, 29, 50], ⟨145, true, (175391/500000)⟩⟩, ⟨.polynomial 121, [98, 29, 78], ⟨456, true, (335549/1000000)⟩⟩, ⟨.polynomial 59, [52, 49, 66], ⟨158, true, (107321/200000)⟩⟩, ⟨.polynomial 133, [80, 50, 66], ⟨568, true, (507893/1000000)⟩⟩, ⟨.polynomial 60, [51, 96, 50], ⟨589, true, (200111/500000)⟩⟩, ⟨.polynomial 122, [3, 80], ⟨345, true, (26899/200000)⟩⟩]
def state76 : List Endpoint := [⟨345, true, (26899/200000)⟩, ⟨589, true, (200111/500000)⟩, ⟨568, true, (507893/1000000)⟩, ⟨158, true, (107321/200000)⟩, ⟨456, true, (335549/1000000)⟩, ⟨145, true, (175391/500000)⟩, ⟨359, true, (40383/100000)⟩, ⟨135, true, (583079/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 146, [0], ⟨135, false, (173101/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [83, 74, 75, 117, 114, 64, 81], ⟨169, true, (152043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [99, 110, 49, 118, 53, 112, 100], ⟨567, true, (102307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [99, 65, 62, 58, 16, 109, 105], ⟨468, true, (63817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [100, 109, 55, 22, 17, 110, 106], ⟨478, true, (135177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [101, 110, 56, 23, 17, 55], ⟨578, true, (24801/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [26, 77, 80, 61, 64, 84], ⟨68, false, (49591/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [21, 3, 119, 122, 23, 19], ⟨56, true, (159961/1000000)⟩⟩]
def state77 : List Endpoint := [⟨56, true, (159961/1000000)⟩, ⟨68, false, (49591/250000)⟩, ⟨578, true, (24801/250000)⟩, ⟨478, true, (135177/1000000)⟩, ⟨468, true, (63817/200000)⟩, ⟨567, true, (102307/1000000)⟩, ⟨169, true, (152043/1000000)⟩, ⟨135, false, (173101/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨56, true, (159961/1000000)⟩, ⟨68, false, (49591/250000)⟩, ⟨578, true, (24801/250000)⟩, ⟨478, true, (135177/1000000)⟩, ⟨468, true, (63817/200000)⟩, ⟨567, true, (102307/1000000)⟩, ⟨169, true, (152043/1000000)⟩, ⟨135, false, (173101/200000)⟩, ⟨589, true, (200111/500000)⟩, ⟨568, true, (507893/1000000)⟩, ⟨158, true, (107321/200000)⟩, ⟨145, true, (175391/500000)⟩, ⟨359, true, (40383/100000)⟩, ⟨135, true, (583079/1000000)⟩, ⟨258, true, (133183/250000)⟩, ⟨235, true, (499827/1000000)⟩, ⟨89, true, (235513/500000)⟩, ⟨18, true, (151817/500000)⟩, ⟨58, true, (377669/500000)⟩, ⟨48, true, (24501/50000)⟩, ⟨48, false, (345689/500000)⟩, ⟨45, false, (318993/500000)⟩, ⟨39, true, (459627/1000000)⟩, ⟨36, false, (11123/50000)⟩, ⟨35, true, (374919/500000)⟩, ⟨34, true, (262209/500000)⟩, ⟨29, true, (149643/500000)⟩, ⟨25, true, (394721/1000000)⟩, ⟨24, true, (88091/250000)⟩, ⟨235, false, (736637/1000000)⟩, ⟨25, false, (314827/500000)⟩, ⟨59, true, (15891/100000)⟩, ⟨689, true, (13237/50000)⟩, ⟨168, true, (58817/500000)⟩, ⟨147, true, (65237/500000)⟩, ⟨259, true, (159687/500000)⟩, ⟨47, true, (9623/50000)⟩, ⟨146, true, (217453/1000000)⟩, ⟨369, true, (249379/1000000)⟩, ⟨346, true, (41807/125000)⟩, ⟨279, true, (50701/200000)⟩, ⟨189, true, (141333/500000)⟩, ⟨139, true, (59153/200000)⟩, ⟨256, true, (3717/25000)⟩, ⟨69, true, (56643/500000)⟩, ⟨389, true, (109509/1000000)⟩, ⟨148, true, (326569/1000000)⟩, ⟨358, true, (5593/50000)⟩, ⟨57, true, (148387/1000000)⟩, ⟨789, true, (209867/1000000)⟩, ⟨379, true, (21783/100000)⟩, ⟨138, true, (11799/100000)⟩, ⟨38, true, (2649/25000)⟩, ⟨15, true, (65741/500000)⟩, ⟨356, true, (498513/1000000)⟩, ⟨129, true, (333899/1000000)⟩, ⟨78, true, (127399/250000)⟩, ⟨357, false, (39683/200000)⟩, ⟨678, true, (309713/1000000)⟩, ⟨367, true, (19043/62500)⟩, ⟨67, true, (106883/1000000)⟩, ⟨78, false, (77033/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨158, false, (412780805903/500000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨145, false, (17566506281/31250000000)⟩, ⟨129, false, (1565492299277/2750000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨123, false, (164018841869/250000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨39, false, (184427270851/220000000000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13683493719/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 62, 65, 66, 68, 70, 71, 73, 76, 77, 79, 82, 86, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [20, 4, 88, 91, 53, 11, 10], ⟨156, true, (8619/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [21, 5, 89, 92, 32, 78, 9], ⟨569, true, (207523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [73, 11, 90, 2, 26, 54], ⟨36, true, (98929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 12, 91, 3, 96, 18, 90], ⟨236, true, (136179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [75, 13, 92, 4, 75], ⟨568, false, (19477/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [76, 7, 61, 53, 98, 20, 92], ⟨237, true, (164801/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [67, 64, 94, 66, 36, 92, 20], ⟨256, false, (159499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [68, 65, 95, 67, 80, 64, 54], ⟨356, false, (301011/500000)⟩⟩]
def state78 : List Endpoint := [⟨356, false, (301011/500000)⟩, ⟨256, false, (159499/500000)⟩, ⟨237, true, (164801/500000)⟩, ⟨568, false, (19477/31250)⟩, ⟨236, true, (136179/1000000)⟩, ⟨36, true, (98929/1000000)⟩, ⟨569, true, (207523/1000000)⟩, ⟨156, true, (8619/40000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [69, 66, 96, 68, 80, 58, 53], ⟨369, false, (514539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [38, 90, 95, 3, 35, 31, 40], ⟨79, true, (214597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [39, 91, 96, 4, 65, 52, 85], ⟨179, true, (37253/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 91, 96, 7, 51, 61, 0], ⟨679, true, (173579/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [79, 18, 96, 97, 99, 63, 57], ⟨368, true, (99779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [5, 18, 72, 94, 86, 36], ⟨37, false, (312891/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [6, 19, 73, 95, 39, 35, 105], ⟨47, false, (163763/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 20, 74, 96, 39, 15], ⟨57, true, (152137/1000000)⟩⟩]
def state79 : List Endpoint := [⟨57, true, (152137/1000000)⟩, ⟨47, false, (163763/500000)⟩, ⟨37, false, (312891/500000)⟩, ⟨368, true, (99779/1000000)⟩, ⟨679, true, (173579/1000000)⟩, ⟨179, true, (37253/250000)⟩, ⟨79, true, (214597/1000000)⟩, ⟨369, false, (514539/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [8, 21, 75, 97, 68, 87, 17], ⟨78, false, (302299/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [9, 22, 76, 98, 24, 97], ⟨137, false, (570353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [10, 23, 77, 99, 10], ⟨367, false, (81343/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [11, 24, 78, 100, 102, 85, 56], ⟨147, false, (3397/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 25, 79, 101, 33, 19], ⟨157, true, (66187/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [13, 26, 80, 102, 33, 19], ⟨579, true, (25171/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [14, 27, 81, 103, 73, 86, 55], ⟨178, false, (64939/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 8,9, false⟩, [15, 28, 82, 104, 68, 86, 55], ⟨789, false, (398867/1000000)⟩⟩]
def state80 : List Endpoint := [⟨789, false, (398867/1000000)⟩, ⟨178, false, (64939/125000)⟩, ⟨579, true, (25171/250000)⟩, ⟨157, true, (66187/500000)⟩, ⟨147, false, (3397/12500)⟩, ⟨367, false, (81343/200000)⟩, ⟨137, false, (570353/1000000)⟩, ⟨78, false, (302299/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [90, 3, 58, 103, 106, 71, 75], ⟨378, true, (101511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [90, 3, 101, 104, 53, 52, 51], ⟨27, true, (330349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [91, 4, 102, 105, 51, 50, 48], ⟨37, true, (532837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [92, 5, 103, 106, 118, 27, 71], ⟨67, true, (4429/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [93, 6, 104, 107, 47, 46, 44], ⟨78, true, (106593/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [94, 7, 105, 108, 112, 42, 71], ⟨137, true, (24087/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [95, 8, 106, 109, 69, 84, 68], ⟨367, true, (159353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [96, 9, 107, 110, 68, 30, 37], ⟨167, true, (44829/250000)⟩⟩]
def state81 : List Endpoint := [⟨167, true, (44829/250000)⟩, ⟨367, true, (159353/500000)⟩, ⟨137, true, (24087/62500)⟩, ⟨78, true, (106593/200000)⟩, ⟨67, true, (4429/40000)⟩, ⟨37, true, (532837/1000000)⟩, ⟨27, true, (330349/1000000)⟩, ⟨378, true, (101511/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨167, true, (44829/250000)⟩, ⟨367, true, (159353/500000)⟩, ⟨137, true, (24087/62500)⟩, ⟨78, true, (106593/200000)⟩, ⟨67, true, (4429/40000)⟩, ⟨37, true, (532837/1000000)⟩, ⟨27, true, (330349/1000000)⟩, ⟨378, true, (101511/1000000)⟩, ⟨789, false, (398867/1000000)⟩, ⟨178, false, (64939/125000)⟩, ⟨579, true, (25171/250000)⟩, ⟨157, true, (66187/500000)⟩, ⟨147, false, (3397/12500)⟩, ⟨367, false, (81343/200000)⟩, ⟨137, false, (570353/1000000)⟩, ⟨78, false, (302299/500000)⟩, ⟨57, true, (152137/1000000)⟩, ⟨47, false, (163763/500000)⟩, ⟨37, false, (312891/500000)⟩, ⟨368, true, (99779/1000000)⟩, ⟨679, true, (173579/1000000)⟩, ⟨179, true, (37253/250000)⟩, ⟨79, true, (214597/1000000)⟩, ⟨369, false, (514539/1000000)⟩, ⟨256, false, (159499/500000)⟩, ⟨237, true, (164801/500000)⟩, ⟨568, false, (19477/31250)⟩, ⟨236, true, (136179/1000000)⟩, ⟨36, true, (98929/1000000)⟩, ⟨569, true, (207523/1000000)⟩, ⟨156, true, (8619/40000)⟩, ⟨56, true, (159961/1000000)⟩, ⟨578, true, (24801/250000)⟩, ⟨478, true, (135177/1000000)⟩, ⟨468, true, (63817/200000)⟩, ⟨567, true, (102307/1000000)⟩, ⟨169, true, (152043/1000000)⟩, ⟨568, true, (507893/1000000)⟩, ⟨158, true, (107321/200000)⟩, ⟨18, true, (151817/500000)⟩, ⟨48, false, (345689/500000)⟩, ⟨24, true, (88091/250000)⟩, ⟨235, false, (736637/1000000)⟩, ⟨59, true, (15891/100000)⟩, ⟨689, true, (13237/50000)⟩, ⟨147, true, (65237/500000)⟩, ⟨259, true, (159687/500000)⟩, ⟨47, true, (9623/50000)⟩, ⟨189, true, (141333/500000)⟩, ⟨256, true, (3717/25000)⟩, ⟨148, true, (326569/1000000)⟩, ⟨358, true, (5593/50000)⟩, ⟨789, true, (209867/1000000)⟩, ⟨379, true, (21783/100000)⟩, ⟨38, true, (2649/25000)⟩, ⟨15, true, (65741/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 41, 42, 49, 52, 60, 61, 63, 64, 66, 67, 68, 73, 75, 78, 79, 81, 82, 84, 85, 94, 95, 97, 100, 102, 103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 10, 65, 67, 50, 38, 48], ⟨178, true, (343913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 11, 66, 68, 35, 38, 45], ⟨678, true, (81523/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [28, 0, 34, 37, 57, 79, 41], ⟨17, true, (36927/250000)⟩⟩, ⟨.polynomial 69, [82, 34, 52], ⟨25, true, (401641/1000000)⟩⟩, ⟨.polynomial 123, [9, 20, 73], ⟨35, true, (388987/500000)⟩⟩, ⟨.polynomial 134, [33, 82, 73], ⟨13, true, (284929/1000000)⟩⟩, ⟨.polynomial 72, [53, 22, 73], ⟨45, true, (437597/1000000)⟩⟩, ⟨.polynomial 73, [85, 82, 41], ⟨48, true, (101017/200000)⟩⟩]
def state82 : List Endpoint := [⟨48, true, (101017/200000)⟩, ⟨45, true, (437597/1000000)⟩, ⟨13, true, (284929/1000000)⟩, ⟨35, true, (388987/500000)⟩, ⟨25, true, (401641/1000000)⟩, ⟨17, true, (36927/250000)⟩, ⟨678, true, (81523/250000)⟩, ⟨178, true, (343913/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 124, [24, 11, 40], ⟨58, true, (392153/500000)⟩⟩, ⟨.polynomial 74, [24, 13, 84], ⟨678, false, (400873/1000000)⟩⟩, ⟨.polynomial 104, [35, 83, 79], ⟨235, true, (257801/500000)⟩⟩, ⟨.polynomial 75, [38, 83, 79], ⟨123, true, (322179/1000000)⟩⟩, ⟨.polynomial 77, [61, 84, 42], ⟨125, true, (91431/200000)⟩⟩, ⟨.polynomial 78, [85, 84, 49], ⟨129, true, (338043/1000000)⟩⟩, ⟨.polynomial 79, [83, 16, 25], ⟨135, true, (305383/500000)⟩⟩, ⟨.polynomial 105, [84, 16, 50], ⟨356, true, (514013/1000000)⟩⟩]
def state83 : List Endpoint := [⟨356, true, (514013/1000000)⟩, ⟨135, true, (305383/500000)⟩, ⟨129, true, (338043/1000000)⟩, ⟨125, true, (91431/200000)⟩, ⟨123, true, (322179/1000000)⟩, ⟨235, true, (257801/500000)⟩, ⟨678, false, (400873/1000000)⟩, ⟨58, true, (392153/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 147, [85, 69, 26], ⟨359, true, (205757/500000)⟩⟩, ⟨.polynomial 135, [84, 62, 28], ⟨145, true, (44481/125000)⟩⟩, ⟨.polynomial 80, [29, 50, 17], ⟨158, true, (575491/1000000)⟩⟩, ⟨.polynomial 81, [54, 51, 17], ⟨568, true, (527603/1000000)⟩⟩, ⟨.polynomial 136, [52, 30, 72], ⟨589, true, (81951/200000)⟩⟩, ⟨.polynomial 125, [101, 24, 27, 75, 39], ⟨28, true, (67571/500000)⟩⟩, ⟨.polynomial 148, [38, 97, 13, 26, 37], ⟨56, true, (83519/500000)⟩⟩, ⟨.polynomial 5, [103, 74, 18, 97, 65], ⟨38, true, (112341/1000000)⟩⟩]
def state84 : List Endpoint := [⟨38, true, (112341/1000000)⟩, ⟨56, true, (83519/500000)⟩, ⟨28, true, (67571/500000)⟩, ⟨589, true, (81951/200000)⟩, ⟨568, true, (527603/1000000)⟩, ⟨158, true, (575491/1000000)⟩, ⟨145, true, (44481/125000)⟩, ⟨359, true, (205757/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 113, [12, 75, 98, 9, 66], ⟨138, true, (7877/62500)⟩⟩, ⟨.polynomial 137, [2, 44, 100, 9, 51], ⟨36, true, (103439/1000000)⟩⟩, ⟨.polynomial 149, [30, 6, 101, 61, 16], ⟨56, true, (169463/1000000)⟩⟩, ⟨.polynomial 139, [32, 62, 31, 96, 40], ⟨57, true, (3187/20000)⟩⟩, ⟨.polynomial 140, [0, 35, 31, 97, 46], ⟨578, true, (52527/500000)⟩⟩, ⟨.polynomial 128, [32, 94, 51, 62, 37], ⟨47, true, (196993/1000000)⟩⟩, ⟨.polynomial 128, [33, 95, 52, 63, 47], ⟨789, true, (119951/500000)⟩⟩, ⟨.polynomial 129, [35, 2, 34, 66, 21], ⟨57, true, (33007/200000)⟩⟩]
def state85 : List Endpoint := [⟨57, true, (33007/200000)⟩, ⟨789, true, (119951/500000)⟩, ⟨47, true, (196993/1000000)⟩, ⟨578, true, (52527/500000)⟩, ⟨57, true, (3187/20000)⟩, ⟨56, true, (169463/1000000)⟩, ⟨36, true, (103439/1000000)⟩, ⟨138, true, (7877/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 150, [29, 1, 35, 53, 41], ⟨79, true, (221079/1000000)⟩⟩, ⟨.polynomial 151, [102, 33, 35, 68, 46], ⟨157, true, (27589/200000)⟩⟩, ⟨.polynomial 152, [69, 3, 5, 54, 24], ⟨579, true, (53357/500000)⟩⟩, ⟨.polynomial 22, [11, 101, 26, 105, 75], ⟨358, true, (120611/1000000)⟩⟩, ⟨.polynomial 141, [55, 5, 43, 80, 26], ⟨389, true, (126751/1000000)⟩⟩, ⟨.polynomial 153, [44, 80, 6, 32, 0, 5, 98], ⟨379, true, (63821/250000)⟩⟩, ⟨.polynomial 130, [7, 115, 86, 42, 59, 113, 47], ⟨69, true, (64933/500000)⟩⟩, ⟨.polynomial 142, [105, 44, 3, 9, 109, 7, 54], ⟨345, true, (29329/200000)⟩⟩]
def state86 : List Endpoint := [⟨345, true, (29329/200000)⟩, ⟨69, true, (64933/500000)⟩, ⟨379, true, (63821/250000)⟩, ⟨389, true, (126751/1000000)⟩, ⟨358, true, (120611/1000000)⟩, ⟨579, true, (53357/500000)⟩, ⟨157, true, (27589/200000)⟩, ⟨79, true, (221079/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨345, true, (29329/200000)⟩, ⟨69, true, (64933/500000)⟩, ⟨379, true, (63821/250000)⟩, ⟨358, true, (120611/1000000)⟩, ⟨579, true, (53357/500000)⟩, ⟨157, true, (27589/200000)⟩, ⟨79, true, (221079/1000000)⟩, ⟨57, true, (33007/200000)⟩, ⟨789, true, (119951/500000)⟩, ⟨47, true, (196993/1000000)⟩, ⟨578, true, (52527/500000)⟩, ⟨56, true, (169463/1000000)⟩, ⟨36, true, (103439/1000000)⟩, ⟨138, true, (7877/62500)⟩, ⟨38, true, (112341/1000000)⟩, ⟨28, true, (67571/500000)⟩, ⟨589, true, (81951/200000)⟩, ⟨568, true, (527603/1000000)⟩, ⟨158, true, (575491/1000000)⟩, ⟨145, true, (44481/125000)⟩, ⟨359, true, (205757/500000)⟩, ⟨356, true, (514013/1000000)⟩, ⟨135, true, (305383/500000)⟩, ⟨129, true, (338043/1000000)⟩, ⟨125, true, (91431/200000)⟩, ⟨235, true, (257801/500000)⟩, ⟨58, true, (392153/500000)⟩, ⟨48, true, (101017/200000)⟩, ⟨45, true, (437597/1000000)⟩, ⟨13, true, (284929/1000000)⟩, ⟨35, true, (388987/500000)⟩, ⟨25, true, (401641/1000000)⟩, ⟨678, true, (81523/250000)⟩, ⟨178, true, (343913/1000000)⟩, ⟨167, true, (44829/250000)⟩, ⟨367, true, (159353/500000)⟩, ⟨137, true, (24087/62500)⟩, ⟨78, true, (106593/200000)⟩, ⟨67, true, (4429/40000)⟩, ⟨37, true, (532837/1000000)⟩, ⟨27, true, (330349/1000000)⟩, ⟨378, true, (101511/1000000)⟩, ⟨178, false, (64939/125000)⟩, ⟨147, false, (3397/12500)⟩, ⟨137, false, (570353/1000000)⟩, ⟨37, false, (312891/500000)⟩, ⟨368, true, (99779/1000000)⟩, ⟨369, false, (514539/1000000)⟩, ⟨256, false, (159499/500000)⟩, ⟨236, true, (136179/1000000)⟩, ⟨569, true, (207523/1000000)⟩, ⟨478, true, (135177/1000000)⟩, ⟨18, true, (151817/500000)⟩, ⟨24, true, (88091/250000)⟩, ⟨59, true, (15891/100000)⟩, ⟨259, true, (159687/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (678487096801/1000000000000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨89, false, (35049/40000)⟩, ⟨58, false, (35049/40000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 52, 54, 58, 59, 63, 64, 67, 69, 73, 79, 81, 83, 86, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 154, [50, 15, 71, 26, 55, 75, 60], ⟨256, true, (37287/250000)⟩⟩, ⟨.polynomial 155, [1, 53, 20, 15, 23, 28, 62], ⟨134, true, (89701/200000)⟩⟩, ⟨.polynomial 110, [9, 76, 12, 82, 39, 27, 63], ⟨237, true, (171141/500000)⟩⟩, ⟨.polynomial 87, [6, 82, 29, 52, 17, 2, 65], ⟨268, true, (76979/500000)⟩⟩, ⟨.polynomial 114, [26, 75, 68, 53, 24, 76, 52], ⟨139, true, (168867/500000)⟩⟩, ⟨.polynomial 88, [23, 76, 21, 77, 69, 1, 53], ⟨189, true, (332121/1000000)⟩⟩, ⟨.polynomial 89, [59, 75, 15, 31, 46, 6, 68], ⟨247, true, (52199/250000)⟩⟩, ⟨.polynomial 156, [47, 10, 44, 32, 22, 76, 69], ⟨278, true, (14951/40000)⟩⟩]
def state87 : List Endpoint := [⟨278, true, (14951/40000)⟩, ⟨247, true, (52199/250000)⟩, ⟨189, true, (332121/1000000)⟩, ⟨139, true, (168867/500000)⟩, ⟨268, true, (76979/500000)⟩, ⟨237, true, (171141/500000)⟩, ⟨134, true, (89701/200000)⟩, ⟨256, true, (37287/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 157, [45, 3, 16, 37, 14, 21, 52], ⟨89, true, (484293/1000000)⟩⟩, ⟨.polynomial 91, [37, 55, 75, 21, 36, 30, 70], ⟨346, true, (357103/1000000)⟩⟩, ⟨.polynomial 158, [74, 22, 86, 31, 64, 78, 57], ⟨15, true, (140323/1000000)⟩⟩, ⟨.polynomial 92, [75, 60, 34, 32, 66, 79, 70], ⟨369, true, (260049/1000000)⟩⟩, ⟨.polynomial 159, [1, 14, 76, 51, 88, 81, 56], ⟨59, true, (82427/500000)⟩⟩, ⟨.polynomial 37, [39, 78, 4, 80, 0, 64, 70], ⟨47, true, (20673/100000)⟩⟩, ⟨.polynomial 94, [38, 79, 78, 7, 37, 81, 57], ⟨259, true, (17179/50000)⟩⟩, ⟨.polynomial 160, [33, 80, 9, 82, 79, 66, 72], ⟨147, true, (71467/500000)⟩⟩]
def state88 : List Endpoint := [⟨147, true, (71467/500000)⟩, ⟨259, true, (17179/50000)⟩, ⟨47, true, (20673/100000)⟩, ⟨59, true, (82427/500000)⟩, ⟨369, true, (260049/1000000)⟩, ⟨15, true, (140323/1000000)⟩, ⟨346, true, (357103/1000000)⟩, ⟨89, true, (484293/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨147, true, (71467/500000)⟩, ⟨259, true, (17179/50000)⟩, ⟨47, true, (20673/100000)⟩, ⟨369, true, (260049/1000000)⟩, ⟨15, true, (140323/1000000)⟩, ⟨346, true, (357103/1000000)⟩, ⟨278, true, (14951/40000)⟩, ⟨237, true, (171141/500000)⟩, ⟨134, true, (89701/200000)⟩, ⟨69, true, (64933/500000)⟩, ⟨358, true, (120611/1000000)⟩, ⟨579, true, (53357/500000)⟩, ⟨157, true, (27589/200000)⟩, ⟨79, true, (221079/1000000)⟩, ⟨57, true, (33007/200000)⟩, ⟨789, true, (119951/500000)⟩, ⟨578, true, (52527/500000)⟩, ⟨56, true, (169463/1000000)⟩, ⟨36, true, (103439/1000000)⟩, ⟨138, true, (7877/62500)⟩, ⟨38, true, (112341/1000000)⟩, ⟨568, true, (527603/1000000)⟩, ⟨356, true, (514013/1000000)⟩, ⟨129, true, (338043/1000000)⟩, ⟨235, true, (257801/500000)⟩, ⟨48, true, (101017/200000)⟩, ⟨35, true, (388987/500000)⟩, ⟨25, true, (401641/1000000)⟩, ⟨678, true, (81523/250000)⟩, ⟨178, true, (343913/1000000)⟩, ⟨167, true, (44829/250000)⟩, ⟨367, true, (159353/500000)⟩, ⟨137, true, (24087/62500)⟩, ⟨78, true, (106593/200000)⟩, ⟨67, true, (4429/40000)⟩, ⟨37, true, (532837/1000000)⟩, ⟨378, true, (101511/1000000)⟩, ⟨178, false, (64939/125000)⟩, ⟨37, false, (312891/500000)⟩, ⟨368, true, (99779/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨125, false, (20777276967/25000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 4, 5, 6, 8, 13, 14, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 37, 39, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 61, 62, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 95, [22, 25, 17, 52, 18, 48, 44], ⟨468, true, (162779/500000)⟩⟩, ⟨.polynomial 131, [37, 58, 34, 51, 21, 31, 39], ⟨168, true, (126483/1000000)⟩⟩, ⟨.polynomial 111, [62, 23, 26, 57, 29, 41, 46], ⟨268, true, (156603/1000000)⟩⟩, ⟨.polynomial 97, [49, 0, 26, 24, 4, 1, 45], ⟨689, true, (284413/1000000)⟩⟩, ⟨.polynomial 117, [8, 19, 50, 37, 60, 20, 41], ⟨59, true, (179013/1000000)⟩⟩, ⟨.polynomial 161, [31, 20, 15, 18, 25, 16, 48], ⟨379, true, (128557/500000)⟩⟩, ⟨.polynomial 47, [24, 64, 11], ⟨34, true, (276771/500000)⟩⟩, ⟨.polynomial 48, [42, 21, 58], ⟨35, true, (98859/125000)⟩⟩]
def state89 : List Endpoint := [⟨35, true, (98859/125000)⟩, ⟨34, true, (276771/500000)⟩, ⟨379, true, (128557/500000)⟩, ⟨59, true, (179013/1000000)⟩, ⟨689, true, (284413/1000000)⟩, ⟨268, true, (156603/1000000)⟩, ⟨168, true, (126483/1000000)⟩, ⟨468, true, (162779/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 49, [26, 42, 39], ⟨37, true, (53287/100000)⟩⟩, ⟨.polynomial 50, [27, 18, 12], ⟨39, true, (246677/500000)⟩⟩, ⟨.polynomial 51, [12, 24, 59], ⟨45, true, (92953/200000)⟩⟩, ⟨.polynomial 100, [0, 54, 51], ⟨48, false, (33023/50000)⟩⟩, ⟨.polynomial 100, [1, 37, 55], ⟨458, true, (749/8000)⟩⟩, ⟨.polynomial 52, [71, 68, 12], ⟨48, true, (255779/500000)⟩⟩, ⟨.polynomial 145, [28, 47, 30], ⟨58, true, (401527/500000)⟩⟩, ⟨.polynomial 101, [70, 24, 11], ⟨89, true, (507279/1000000)⟩⟩]
def state90 : List Endpoint := [⟨89, true, (507279/1000000)⟩, ⟨58, true, (401527/500000)⟩, ⟨48, true, (255779/500000)⟩, ⟨458, true, (749/8000)⟩, ⟨48, false, (33023/50000)⟩, ⟨45, true, (92953/200000)⟩, ⟨39, true, (246677/500000)⟩, ⟨37, true, (53287/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 54, [23, 70, 67], ⟨235, true, (264141/500000)⟩⟩, ⟨.polynomial 56, [71, 23, 33], ⟨258, true, (571829/1000000)⟩⟩, ⟨.polynomial 103, [69, 50, 30], ⟨135, true, (616337/1000000)⟩⟩, ⟨.polynomial 57, [70, 13, 30], ⟨359, true, (114207/250000)⟩⟩, ⟨.polynomial 58, [69, 20, 32], ⟨145, true, (373879/1000000)⟩⟩, ⟨.polynomial 162, [70, 68, 32], ⟨459, true, (146357/500000)⟩⟩, ⟨.polynomial 59, [34, 38, 51], ⟨158, true, (18341/31250)⟩⟩, ⟨.polynomial 60, [39, 34, 38], ⟨589, true, (45167/100000)⟩⟩]
def state91 : List Endpoint := [⟨589, true, (45167/100000)⟩, ⟨158, true, (18341/31250)⟩, ⟨459, true, (146357/500000)⟩, ⟨145, true, (373879/1000000)⟩, ⟨359, true, (114207/250000)⟩, ⟨135, true, (616337/1000000)⟩, ⟨258, true, (571829/1000000)⟩, ⟨235, true, (264141/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨589, true, (45167/100000)⟩, ⟨158, true, (18341/31250)⟩, ⟨459, true, (146357/500000)⟩, ⟨145, true, (373879/1000000)⟩, ⟨359, true, (114207/250000)⟩, ⟨135, true, (616337/1000000)⟩, ⟨258, true, (571829/1000000)⟩, ⟨235, true, (264141/500000)⟩, ⟨89, true, (507279/1000000)⟩, ⟨58, true, (401527/500000)⟩, ⟨48, true, (255779/500000)⟩, ⟨458, true, (749/8000)⟩, ⟨48, false, (33023/50000)⟩, ⟨45, true, (92953/200000)⟩, ⟨39, true, (246677/500000)⟩, ⟨37, true, (53287/100000)⟩, ⟨35, true, (98859/125000)⟩, ⟨34, true, (276771/500000)⟩, ⟨379, true, (128557/500000)⟩, ⟨59, true, (179013/1000000)⟩, ⟨147, true, (71467/500000)⟩, ⟨15, true, (140323/1000000)⟩, ⟨237, true, (171141/500000)⟩, ⟨134, true, (89701/200000)⟩, ⟨69, true, (64933/500000)⟩, ⟨358, true, (120611/1000000)⟩, ⟨579, true, (53357/500000)⟩, ⟨57, true, (33007/200000)⟩, ⟨56, true, (169463/1000000)⟩, ⟨36, true, (103439/1000000)⟩, ⟨138, true, (7877/62500)⟩, ⟨38, true, (112341/1000000)⟩, ⟨678, true, (81523/250000)⟩, ⟨78, true, (106593/200000)⟩, ⟨67, true, (4429/40000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨35, false, (437709/500000)⟩, ⟨29, false, (3043730616239/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 28, 31, 32, 33, 34, 35, 38, 41, 42, 43, 44, 52, 57, 58, 65, 67, 68, 69, 71, 73, 75, 76, 77, 78, 79, 82, 83] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 163, [23], ⟨145, false, (110299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [39, 44, 25, 48, 17, 8, 5], ⟨356, true, (132433/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [40, 45, 26, 49, 17, 24, 20], ⟨367, true, (323441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [41, 46, 27, 50, 30, 47, 29], ⟨567, true, (10741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [42, 47, 28, 51, 13, 10, 4], ⟨568, true, (538917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [42, 3, 33, 34, 42], ⟨36, false, (176223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [43, 4, 34, 35, 37, 42], ⟨68, false, (154639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 5, 35, 36, 17, 49, 18], ⟨468, true, (346351/1000000)⟩⟩]
def state92 : List Endpoint := [⟨468, true, (346351/1000000)⟩, ⟨68, false, (154639/1000000)⟩, ⟨36, false, (176223/1000000)⟩, ⟨568, true, (538917/1000000)⟩, ⟨567, true, (10741/100000)⟩, ⟨367, true, (323441/1000000)⟩, ⟨356, true, (132433/250000)⟩, ⟨145, false, (110299/200000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [45, 49, 35, 23, 39, 44], ⟨78, false, (298387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [46, 50, 36, 24, 18, 34], ⟨578, true, (2161/20000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [22, 2, 55, 56, 23, 19], ⟨56, true, (89261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [23, 3, 56, 57, 32, 14, 12], ⟨156, true, (118047/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [24, 4, 57, 58, 31, 14, 12], ⟨569, true, (29177/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [49, 8, 58, 2, 29, 44], ⟨36, true, (106829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [50, 4, 47, 41, 51, 39], ⟨357, false, (31069/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 47, 60, 49, 52, 0, 40], ⟨356, false, (578401/1000000)⟩⟩]
def state93 : List Endpoint := [⟨356, false, (578401/1000000)⟩, ⟨357, false, (31069/200000)⟩, ⟨36, true, (106829/1000000)⟩, ⟨569, true, (29177/125000)⟩, ⟨156, true, (118047/500000)⟩, ⟨56, true, (89261/500000)⟩, ⟨578, true, (2161/20000)⟩, ⟨78, false, (298387/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [0, 12, 13, 57, 53, 10], ⟨37, false, (60043/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [1, 13, 14, 58, 48, 53, 10], ⟨78, false, (4613/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [2, 14, 15, 59, 23, 6], ⟨157, true, (30483/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [3, 15, 16, 60, 44, 14], ⟨578, true, (109049/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [4, 16, 17, 61, 24, 7], ⟨579, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [20, 2, 41, 61, 63, 46, 51], ⟨378, true, (52863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [57, 1, 61, 62, 39, 38, 36], ⟨37, true, (569887/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 2, 62, 63, 69, 12, 47], ⟨67, true, (14733/125000)⟩⟩]
def state94 : List Endpoint := [⟨67, true, (14733/125000)⟩, ⟨37, true, (569887/1000000)⟩, ⟨378, true, (52863/500000)⟩, ⟨579, true, (30591/250000)⟩, ⟨578, true, (109049/1000000)⟩, ⟨157, true, (30483/200000)⟩, ⟨78, false, (4613/8000)⟩, ⟨37, false, (60043/100000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨67, true, (14733/125000)⟩, ⟨37, true, (569887/1000000)⟩, ⟨378, true, (52863/500000)⟩, ⟨579, true, (30591/250000)⟩, ⟨578, true, (109049/1000000)⟩, ⟨78, false, (4613/8000)⟩, ⟨37, false, (60043/100000)⟩, ⟨36, true, (106829/1000000)⟩, ⟨567, true, (10741/100000)⟩, ⟨89, true, (507279/1000000)⟩, ⟨58, true, (401527/500000)⟩, ⟨48, true, (255779/500000)⟩, ⟨459, false, (228881091381/500000000000)⟩, ⟨58, false, (35049/40000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 6, 7, 10, 20, 32, 33, 34, 59, 60, 63, 64, 65, 69] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [12, 3, 14, 15, 11, 10, 9], ⟨78, true, (568513/1000000)⟩⟩, ⟨.polynomial 71, [7, 8, 1], ⟨367, false, (375737/1000000)⟩⟩, ⟨.polynomial 124, [15, 1, 6], ⟨57, false, (198663/1000000)⟩⟩, ⟨.polynomial 74, [8, 3, 20], ⟨678, false, (365761/1000000)⟩⟩, ⟨.polynomial 139, [5, 12, 4, 20, 1], ⟨367, true, (363293/1000000)⟩⟩, ⟨.polynomial 139, [2, 3, 5, 21, 13], ⟨37, false, (592903/1000000)⟩⟩, ⟨.polynomial 164, [6, 8, 5, 1, 2], ⟨37, true, (299373/500000)⟩⟩]
def state95 : List Endpoint := [⟨37, true, (299373/500000)⟩, ⟨37, false, (592903/1000000)⟩, ⟨367, true, (363293/1000000)⟩, ⟨678, false, (365761/1000000)⟩, ⟨57, false, (198663/1000000)⟩, ⟨367, false, (375737/1000000)⟩, ⟨78, true, (568513/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 0) (u := 1) (low := (299373/500000)) (high := (592903/1000000))
    hstate95 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmmmppp
