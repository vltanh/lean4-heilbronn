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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRmppmp

/-! The scalar contradiction of the AB/EF route Rmppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpppm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-55778680723/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((29967533319/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-549020859/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-60159737/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-52827452383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1807045041/55000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (26356375261/50000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨356, false, (657571/1000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨129, false, (137675196171/250000000000)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨235, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨14, false, (3761/5000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨27, false, (823429170129/1255000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (13023832449/100000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35399718713/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (26356375261/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((26356375261/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (93847164737/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((93847164737/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (28105524599/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((28105524599/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (29187036317/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((29187036317/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (657571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((657571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874203/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874203/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (16505007781/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((16505007781/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (562142386343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((562142386343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (54773/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((54773/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (137675196171/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((137675196171/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (750571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((750571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (54773/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((54773/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54741591881/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54741591881/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (750571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((750571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (6575752531/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((6575752531/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (871406885147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((871406885147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (13108432539/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((13108432539/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (3761/5000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((3761/5000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (4167827673/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4167827673/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (56945653353/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((56945653353/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3287877483/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3287877483/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874203/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874203/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (830512066539/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((830512066539/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (30467356629/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((30467356629/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (823429170129/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((823429170129/1255000000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (13023832449/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-13023832449/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4376577059/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4376577059/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (21894475401/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21894475401/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125797/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125797/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1179631263/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1179631263/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (35399718713/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35399718713/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (1,[346, 25]), (-1,[46, 235]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (1,[157, 249]), (-1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C81.terms (by
      have h := p.upper_area.2
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    signed_clause hs C88.terms (by
      have h := p.upper_area.1
      norm_num [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 62, 36], ⟨125, true, (158119/500000)⟩⟩, ⟨.polynomial 1, [1, 42, 38], ⟨179, false, (42641/125000)⟩⟩, ⟨.polynomial 2, [87, 82, 85, 83, 27], ⟨18, true, (59361/500000)⟩⟩, ⟨.polynomial 3, [89, 80, 88, 82, 25], ⟨15, true, (27139/250000)⟩⟩, ⟨.polynomial 4, [90, 79, 88, 84, 27], ⟨56, true, (19863/125000)⟩⟩, ⟨.polynomial 5, [97, 66, 96, 72, 18], ⟨29, true, (103313/1000000)⟩⟩, ⟨.polynomial 6, [92, 60, 89, 62, 32], ⟨358, true, (119973/1000000)⟩⟩, ⟨.polynomial 7, [75, 49, 74, 50, 21], ⟨489, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (106073/1000000)⟩, ⟨358, true, (119973/1000000)⟩, ⟨29, true, (103313/1000000)⟩, ⟨56, true, (19863/125000)⟩, ⟨15, true, (27139/250000)⟩, ⟨18, true, (59361/500000)⟩, ⟨179, false, (42641/125000)⟩, ⟨125, true, (158119/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 45, 75, 49, 8], ⟨247, true, (25711/125000)⟩⟩, ⟨.polynomial 9, [64, 52, 63, 54, 17], ⟨148, true, (118601/1000000)⟩⟩, ⟨.polynomial 10, [65, 47, 63, 51, 10], ⟨347, true, (126479/1000000)⟩⟩, ⟨.polynomial 11, [97, 45, 7, 60, 17], ⟨59, true, (54237/500000)⟩⟩, ⟨.polynomial 12, [98, 45, 7, 62, 17], ⟨57, true, (193/1600)⟩⟩, ⟨.polynomial 13, [12, 63, 78, 65, 30], ⟨157, true, (93411/1000000)⟩⟩, ⟨.polynomial 14, [99, 54, 91, 69, 17], ⟨14, true, (21479/125000)⟩⟩, ⟨.polynomial 14, [100, 55, 92, 70, 35], ⟨139, true, (157623/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (157623/1000000)⟩, ⟨14, true, (21479/125000)⟩, ⟨157, true, (93411/1000000)⟩, ⟨57, true, (193/1600)⟩, ⟨59, true, (54237/500000)⟩, ⟨347, true, (126479/1000000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨247, true, (25711/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [99, 59, 96, 70, 20], ⟨48, true, (24447/250000)⟩⟩, ⟨.polynomial 16, [11, 57, 94, 84, 36], ⟨129, true, (11129/100000)⟩⟩, ⟨.polynomial 17, [73, 5, 59, 104, 7, 14, 39], ⟨137, true, (189989/1000000)⟩⟩, ⟨.polynomial 18, [59, 109, 1, 101, 86, 97, 32], ⟨69, true, (11513/100000)⟩⟩, ⟨.polynomial 19, [88, 0, 12, 110, 87, 95, 29], ⟨46, true, (97121/1000000)⟩⟩, ⟨.polynomial 20, [61, 109, 3, 4, 88, 18, 34], ⟨89, true, (24421/125000)⟩⟩, ⟨.polynomial 21, [88, 0, 80, 102, 85, 97, 49], ⟨569, true, (63239/500000)⟩⟩, ⟨.polynomial 22, [83, 1, 80, 98, 81, 97, 50], ⟨679, true, (23813/250000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (23813/250000)⟩, ⟨569, true, (63239/500000)⟩, ⟨89, true, (24421/125000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨69, true, (11513/100000)⟩, ⟨137, true, (189989/1000000)⟩, ⟨129, true, (11129/100000)⟩, ⟨48, true, (24447/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [111, 90, 3, 97, 108, 94, 53], ⟨346, true, (23009/200000)⟩⟩, ⟨.polynomial 24, [109, 89, 100, 98, 108, 91, 54], ⟨368, true, (112813/1000000)⟩⟩, ⟨.polynomial 25, [67, 90, 64, 25, 16, 91, 40], ⟨178, true, (96213/1000000)⟩⟩, ⟨.polynomial 26, [68, 90, 64, 26, 67, 92, 41], ⟨179, true, (14729/125000)⟩⟩, ⟨.polynomial 27, [69, 86, 65, 90, 68, 88, 26], ⟨246, true, (12677/100000)⟩⟩, ⟨.polynomial 28, [84, 87, 77, 96, 4, 11, 44], ⟨146, true, (31461/200000)⟩⟩, ⟨.polynomial 29, [70, 102, 12, 5, 97, 78, 43], ⟨369, true, (117931/1000000)⟩⟩, ⟨.polynomial 30, [104, 72, 81, 100, 96, 86, 33], ⟨237, true, (98337/500000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (98337/500000)⟩, ⟨369, true, (117931/1000000)⟩, ⟨146, true, (31461/200000)⟩, ⟨246, true, (12677/100000)⟩, ⟨179, true, (14729/125000)⟩, ⟨178, true, (96213/1000000)⟩, ⟨368, true, (112813/1000000)⟩, ⟨346, true, (23009/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [83, 73, 65, 87, 82, 2, 34], ⟨367, true, (144633/1000000)⟩⟩, ⟨.polynomial 32, [119, 74, 29, 22, 118, 77, 39], ⟨47, true, (7451/62500)⟩⟩, ⟨.polynomial 33, [118, 69, 8, 30, 109, 86, 57], ⟨156, true, (27709/200000)⟩⟩, ⟨.polynomial 34, [87, 111, 31, 2, 120, 68, 60], ⟨167, true, (471/5000)⟩⟩, ⟨.polynomial 35, [88, 111, 32, 10, 121, 68, 61], ⟨168, true, (14961/100000)⟩⟩, ⟨.polynomial 36, [77, 96, 19, 76, 104, 0, 50], ⟨689, true, (79993/500000)⟩⟩, ⟨.polynomial 37, [124, 11, 34, 85, 123, 69, 44], ⟨78, true, (117609/1000000)⟩⟩, ⟨.polynomial 38, [123, 18, 14], ⟨34, true, (152583/500000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (152583/500000)⟩, ⟨78, true, (117609/1000000)⟩, ⟨689, true, (79993/500000)⟩, ⟨168, true, (14961/100000)⟩, ⟨167, true, (471/5000)⟩, ⟨156, true, (27709/200000)⟩, ⟨47, true, (7451/62500)⟩, ⟨367, true, (144633/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (152583/500000)⟩, ⟨78, true, (117609/1000000)⟩, ⟨689, true, (79993/500000)⟩, ⟨168, true, (14961/100000)⟩, ⟨167, true, (471/5000)⟩, ⟨156, true, (27709/200000)⟩, ⟨47, true, (7451/62500)⟩, ⟨367, true, (144633/1000000)⟩, ⟨237, true, (98337/500000)⟩, ⟨369, true, (117931/1000000)⟩, ⟨246, true, (12677/100000)⟩, ⟨179, true, (14729/125000)⟩, ⟨178, true, (96213/1000000)⟩, ⟨368, true, (112813/1000000)⟩, ⟨679, true, (23813/250000)⟩, ⟨569, true, (63239/500000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨137, true, (189989/1000000)⟩, ⟨129, true, (11129/100000)⟩, ⟨48, true, (24447/250000)⟩, ⟨139, true, (157623/1000000)⟩, ⟨14, true, (21479/125000)⟩, ⟨157, true, (93411/1000000)⟩, ⟨57, true, (193/1600)⟩, ⟨59, true, (54237/500000)⟩, ⟨347, true, (126479/1000000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨358, true, (119973/1000000)⟩, ⟨15, true, (27139/250000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨129, false, (137675196171/250000000000)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨235, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨27, false, (823429170129/1255000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 81, 82, 83, 84, 86, 88, 89, 90, 92, 94, 95, 96, 98, 99, 100, 102, 105, 106, 108, 109, 111, 112, 115, 116, 117, 118, 124, 125, 126, 128, 129, 130, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [54, 23, 73], ⟨37, false, (330289/500000)⟩⟩, ⟨.polynomial 40, [93, 89, 14], ⟨38, true, (298813/1000000)⟩⟩, ⟨.polynomial 41, [25, 3, 62], ⟨58, true, (165617/500000)⟩⟩, ⟨.polynomial 42, [11, 85, 76], ⟨235, true, (191337/500000)⟩⟩, ⟨.polynomial 43, [31, 46, 68], ⟨279, false, (7221/12500)⟩⟩, ⟨.polynomial 44, [88, 86, 10], ⟨125, true, (64909/200000)⟩⟩, ⟨.polynomial 45, [89, 84, 21], ⟨259, true, (156239/500000)⟩⟩, ⟨.polynomial 46, [88, 87, 11], ⟨127, true, (1401/5000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (1401/5000)⟩, ⟨259, true, (156239/500000)⟩, ⟨125, true, (64909/200000)⟩, ⟨279, false, (7221/12500)⟩, ⟨235, true, (191337/500000)⟩, ⟨58, true, (165617/500000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨37, false, (330289/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [89, 87, 11], ⟨128, true, (33561/100000)⟩⟩, ⟨.polynomial 48, [89, 87, 23], ⟨279, true, (70313/250000)⟩⟩, ⟨.polynomial 49, [89, 88, 12], ⟨289, true, (172993/500000)⟩⟩, ⟨.polynomial 50, [36, 81, 75], ⟨349, true, (312479/1000000)⟩⟩, ⟨.polynomial 51, [85, 19, 74], ⟨356, true, (330633/1000000)⟩⟩, ⟨.polynomial 52, [79, 77, 24], ⟨149, true, (37979/125000)⟩⟩, ⟨.polynomial 53, [36, 74, 26], ⟨158, true, (4416/15625)⟩⟩, ⟨.polynomial 54, [111, 10], ⟨29, true, (2429/20000)⟩⟩]
def state6 : List Endpoint := [⟨29, true, (2429/20000)⟩, ⟨158, true, (4416/15625)⟩, ⟨149, true, (37979/125000)⟩, ⟨356, true, (330633/1000000)⟩, ⟨349, true, (312479/1000000)⟩, ⟨289, true, (172993/500000)⟩, ⟨279, true, (70313/250000)⟩, ⟨128, true, (33561/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [109, 15], ⟨17, true, (49421/500000)⟩⟩, ⟨.polynomial 56, [13, 61], ⟨234, true, (24913/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 28, 34, 115, 16, 104, 93], ⟨368, true, (32703/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [76, 99, 108, 116, 19, 1, 44], ⟨346, true, (30087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 99, 108, 117, 41, 105, 46], ⟨146, true, (186843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 100, 109, 118, 27, 48, 86], ⟨467, true, (116319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 101, 110, 119, 5, 14, 34], ⟨167, true, (63771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [78, 3, 39, 115, 113, 43, 9], ⟨169, true, (24833/200000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (24833/200000)⟩, ⟨167, true, (63771/500000)⟩, ⟨467, true, (116319/1000000)⟩, ⟨146, true, (186843/1000000)⟩, ⟨346, true, (30087/200000)⟩, ⟨368, true, (32703/250000)⟩, ⟨234, true, (24913/200000)⟩, ⟨17, true, (49421/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 95, 115, 116, 43, 99, 50], ⟨468, true, (97297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [77, 6, 113, 117, 119, 22], ⟨56, true, (83717/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 7, 114, 118, 80, 55], ⟨356, false, (35567/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 8, 115, 119, 57, 101, 12], ⟨156, true, (19073/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 97, 51, 34, 118, 14, 91], ⟨179, true, (129857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [76, 102, 111, 37, 23, 103], ⟨157, true, (94441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 101, 111, 117, 23, 102, 93], ⟨569, true, (75173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 102, 112, 118, 21, 101, 2], ⟨679, true, (31209/250000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (31209/250000)⟩, ⟨569, true, (75173/500000)⟩, ⟨157, true, (94441/1000000)⟩, ⟨179, true, (129857/1000000)⟩, ⟨156, true, (19073/100000)⟩, ⟨356, false, (35567/62500)⟩, ⟨56, true, (83717/500000)⟩, ⟨468, true, (97297/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (31209/250000)⟩, ⟨569, true, (75173/500000)⟩, ⟨157, true, (94441/1000000)⟩, ⟨156, true, (19073/100000)⟩, ⟨356, false, (35567/62500)⟩, ⟨56, true, (83717/500000)⟩, ⟨468, true, (97297/1000000)⟩, ⟨169, true, (24833/200000)⟩, ⟨167, true, (63771/500000)⟩, ⟨467, true, (116319/1000000)⟩, ⟨146, true, (186843/1000000)⟩, ⟨368, true, (32703/250000)⟩, ⟨234, true, (24913/200000)⟩, ⟨29, true, (2429/20000)⟩, ⟨149, true, (37979/125000)⟩, ⟨356, true, (330633/1000000)⟩, ⟨349, true, (312479/1000000)⟩, ⟨289, true, (172993/500000)⟩, ⟨279, true, (70313/250000)⟩, ⟨128, true, (33561/100000)⟩, ⟨235, true, (191337/500000)⟩, ⟨168, true, (14961/100000)⟩, ⟨367, true, (144633/1000000)⟩, ⟨369, true, (117931/1000000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨137, true, (189989/1000000)⟩, ⟨129, true, (11129/100000)⟩, ⟨59, true, (54237/500000)⟩, ⟨347, true, (126479/1000000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨15, true, (27139/250000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨129, false, (137675196171/250000000000)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 28, 35, 39, 41, 48, 49, 50, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 129, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 23, 75, 83, 91, 87, 85], ⟨16, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [45, 64, 19, 31, 46, 43], ⟨127, false, (353301/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [45, 3, 77, 81, 48, 36], ⟨456, false, (9018/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 11, 79, 80, 15, 76, 31], ⟨346, true, (33211/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 6, 29, 74, 76, 70, 33], ⟨478, true, (95723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 66, 27, 75, 92, 37, 4], ⟨17, true, (68817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [10, 67, 28, 76, 77, 9], ⟨157, true, (102693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 0, 71, 74, 31, 12, 6], ⟨67, true, (22377/200000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (22377/200000)⟩, ⟨157, true, (102693/1000000)⟩, ⟨17, true, (68817/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨346, true, (33211/200000)⟩, ⟨456, false, (9018/15625)⟩, ⟨127, false, (353301/500000)⟩, ⟨16, true, (58023/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 1, 72, 75, 4, 23, 77], ⟨367, true, (72831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 2, 73, 76, 15, 69, 30], ⟨678, true, (68007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [7, 71, 19, 77, 24, 72, 17], ⟨179, true, (65997/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [44, 0, 74, 75, 56, 53], ⟨127, false, (663971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [45, 1, 75, 76, 92, 31, 29], ⟨278, true, (45109/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [46, 2, 76, 77, 57, 39], ⟨279, false, (273751/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [47, 3, 77, 78, 87, 30], ⟨347, true, (26477/200000)⟩⟩, ⟨.polynomial 57, [103, 68], ⟨58, true, (193879/500000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (193879/500000)⟩, ⟨347, true, (26477/200000)⟩, ⟨279, false, (273751/500000)⟩, ⟨278, true, (45109/250000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨179, true, (65997/500000)⟩, ⟨678, true, (68007/500000)⟩, ⟨367, true, (72831/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [8, 77], ⟨35, true, (142347/200000)⟩⟩, ⟨.polynomial 59, [93, 26], ⟨249, true, (716169/1000000)⟩⟩, ⟨.polynomial 60, [108, 10, 94], ⟨27, true, (59577/200000)⟩⟩, ⟨.polynomial 61, [105, 18, 88], ⟨13, true, (151023/500000)⟩⟩, ⟨.polynomial 62, [106, 104, 31], ⟨38, true, (79203/250000)⟩⟩, ⟨.polynomial 0, [100, 98, 24], ⟨125, true, (37673/100000)⟩⟩, ⟨.polynomial 63, [100, 9, 81], ⟨258, true, (91609/250000)⟩⟩, ⟨.polynomial 64, [102, 98, 24], ⟨259, true, (168173/500000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (168173/500000)⟩, ⟨258, true, (91609/250000)⟩, ⟨125, true, (37673/100000)⟩, ⟨38, true, (79203/250000)⟩, ⟨13, true, (151023/500000)⟩, ⟨27, true, (59577/200000)⟩, ⟨249, true, (716169/1000000)⟩, ⟨35, true, (142347/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [101, 100, 32], ⟨127, true, (156771/500000)⟩⟩, ⟨.polynomial 66, [101, 100, 25], ⟨279, true, (77709/250000)⟩⟩, ⟨.polynomial 67, [11, 94, 89], ⟨349, true, (63677/200000)⟩⟩, ⟨.polynomial 68, [97, 18, 88], ⟨356, true, (165831/500000)⟩⟩, ⟨.polynomial 69, [95, 92, 21], ⟨145, true, (288693/1000000)⟩⟩, ⟨.polynomial 70, [96, 38, 90], ⟨456, true, (302319/1000000)⟩⟩, ⟨.polynomial 1, [94, 93, 19], ⟨149, true, (158997/500000)⟩⟩, ⟨.polynomial 71, [92, 90, 21], ⟨568, true, (161007/500000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (161007/500000)⟩, ⟨149, true, (158997/500000)⟩, ⟨456, true, (302319/1000000)⟩, ⟨145, true, (288693/1000000)⟩, ⟨356, true, (165831/500000)⟩, ⟨349, true, (63677/200000)⟩, ⟨279, true, (77709/250000)⟩, ⟨127, true, (156771/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨568, true, (161007/500000)⟩, ⟨149, true, (158997/500000)⟩, ⟨456, true, (302319/1000000)⟩, ⟨145, true, (288693/1000000)⟩, ⟨356, true, (165831/500000)⟩, ⟨349, true, (63677/200000)⟩, ⟨279, true, (77709/250000)⟩, ⟨127, true, (156771/500000)⟩, ⟨259, true, (168173/500000)⟩, ⟨258, true, (91609/250000)⟩, ⟨125, true, (37673/100000)⟩, ⟨38, true, (79203/250000)⟩, ⟨13, true, (151023/500000)⟩, ⟨27, true, (59577/200000)⟩, ⟨249, true, (716169/1000000)⟩, ⟨35, true, (142347/200000)⟩, ⟨58, true, (193879/500000)⟩, ⟨279, false, (273751/500000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨67, true, (22377/200000)⟩, ⟨17, true, (68817/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨346, true, (33211/200000)⟩, ⟨16, true, (58023/500000)⟩, ⟨356, false, (35567/62500)⟩, ⟨468, true, (97297/1000000)⟩, ⟨146, true, (186843/1000000)⟩, ⟨234, true, (24913/200000)⟩, ⟨29, true, (2429/20000)⟩, ⟨235, true, (191337/500000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨59, true, (54237/500000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨15, true, (27139/250000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 26, 27, 28, 31, 36, 38, 42, 44, 45, 52, 56, 59, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [12, 16, 11, 34, 53], ⟨18, true, (34663/200000)⟩⟩, ⟨.polynomial 3, [16, 83, 13, 32, 52], ⟨15, true, (118713/1000000)⟩⟩, ⟨.polynomial 4, [17, 83, 85, 18, 54], ⟨56, true, (89781/500000)⟩⟩, ⟨.polynomial 72, [35, 76, 17, 77, 20], ⟨246, true, (39147/250000)⟩⟩, ⟨.polynomial 6, [19, 74, 15, 76, 58], ⟨358, true, (63843/500000)⟩⟩, ⟨.polynomial 73, [32, 38, 19, 75, 45], ⟨248, true, (48359/500000)⟩⟩, ⟨.polynomial 7, [0, 69, 20, 70, 51], ⟨489, true, (109563/1000000)⟩⟩, ⟨.polynomial 8, [85, 68, 21, 69, 42], ⟨247, true, (131/625)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (131/625)⟩, ⟨489, true, (109563/1000000)⟩, ⟨248, true, (48359/500000)⟩, ⟨358, true, (63843/500000)⟩, ⟨246, true, (39147/250000)⟩, ⟨56, true, (89781/500000)⟩, ⟨15, true, (118713/1000000)⟩, ⟨18, true, (34663/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [79, 72, 78, 11, 49], ⟨148, true, (30051/250000)⟩⟩, ⟨.polynomial 10, [80, 70, 14, 71, 44], ⟨347, true, (133427/1000000)⟩⟩, ⟨.polynomial 12, [25, 69, 7, 78, 34], ⟨57, true, (145659/1000000)⟩⟩, ⟨.polynomial 14, [23, 12, 93, 82, 48], ⟨14, true, (198221/1000000)⟩⟩, ⟨.polynomial 15, [23, 76, 28, 82, 50], ⟨48, true, (4939/40000)⟩⟩, ⟨.polynomial 16, [41, 14, 95, 27, 62], ⟨129, true, (5017/40000)⟩⟩, ⟨.polynomial 74, [91, 25, 14, 101, 23, 97, 67], ⟨268, true, (53471/500000)⟩⟩, ⟨.polynomial 18, [16, 100, 1, 45, 29, 38, 59], ⟨69, true, (891/6250)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (891/6250)⟩, ⟨268, true, (53471/500000)⟩, ⟨129, true, (5017/40000)⟩, ⟨48, true, (4939/40000)⟩, ⟨14, true, (198221/1000000)⟩, ⟨57, true, (145659/1000000)⟩, ⟨347, true, (133427/1000000)⟩, ⟨148, true, (30051/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [10, 0, 9, 101, 30, 97, 58], ⟨46, true, (103359/1000000)⟩⟩, ⟨.polynomial 20, [18, 101, 3, 4, 31, 16, 61], ⟨89, true, (26069/100000)⟩⟩, ⟨.polynomial 21, [95, 0, 91, 34, 26, 99, 73], ⟨569, true, (165331/1000000)⟩⟩, ⟨.polynomial 24, [102, 28, 100, 48, 30, 96, 75], ⟨368, true, (143667/1000000)⟩⟩, ⟨.polynomial 25, [82, 29, 41, 30, 11, 96, 65], ⟨178, true, (117853/1000000)⟩⟩, ⟨.polynomial 26, [83, 29, 82, 31, 22, 97, 66], ⟨179, true, (13897/100000)⟩⟩, ⟨.polynomial 29, [23, 102, 8, 44, 36, 89, 66], ⟨369, true, (133587/1000000)⟩⟩, ⟨.polynomial 30, [52, 85, 91, 101, 99, 94, 59], ⟨237, true, (213827/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (213827/1000000)⟩, ⟨369, true, (133587/1000000)⟩, ⟨179, true, (13897/100000)⟩, ⟨178, true, (117853/1000000)⟩, ⟨368, true, (143667/1000000)⟩, ⟨569, true, (165331/1000000)⟩, ⟨89, true, (26069/100000)⟩, ⟨46, true, (103359/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [28, 86, 83, 95, 92, 50, 60], ⟨367, true, (158233/1000000)⟩⟩, ⟨.polynomial 32, [40, 87, 23, 15, 37, 90, 64], ⟨47, true, (125967/1000000)⟩⟩, ⟨.polynomial 75, [36, 87, 33, 89, 102, 27, 69], ⟨157, true, (26749/250000)⟩⟩, ⟨.polynomial 35, [96, 108, 25, 7, 39, 27, 80], ⟨168, true, (177327/1000000)⟩⟩, ⟨.polynomial 36, [29, 13, 14, 53, 42, 0, 72], ⟨689, true, (98877/500000)⟩⟩, ⟨.polynomial 76, [114, 110, 14], ⟨28, true, (146471/500000)⟩⟩, ⟨.polynomial 38, [113, 13, 52], ⟨34, true, (181207/500000)⟩⟩, ⟨.polynomial 77, [114, 50, 6], ⟨37, true, (181559/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (181559/500000)⟩, ⟨34, true, (181207/500000)⟩, ⟨28, true, (146471/500000)⟩, ⟨689, true, (98877/500000)⟩, ⟨168, true, (177327/1000000)⟩, ⟨157, true, (26749/250000)⟩, ⟨47, true, (125967/1000000)⟩, ⟨367, true, (158233/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [115, 113, 12], ⟨38, true, (329667/1000000)⟩⟩, ⟨.polynomial 42, [9, 109, 101], ⟨235, true, (399827/1000000)⟩⟩, ⟨.polynomial 45, [111, 107, 15], ⟨259, true, (351331/1000000)⟩⟩, ⟨.polynomial 47, [110, 20, 7], ⟨128, true, (377269/1000000)⟩⟩, ⟨.polynomial 49, [21, 109, 7], ⟨289, true, (6214/15625)⟩⟩, ⟨.polynomial 50, [27, 103, 98], ⟨349, true, (319427/1000000)⟩⟩, ⟨.polynomial 51, [106, 13, 97], ⟨356, true, (344233/1000000)⟩⟩, ⟨.polynomial 78, [104, 101, 12], ⟨145, true, (73249/250000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (73249/250000)⟩, ⟨356, true, (344233/1000000)⟩, ⟨349, true, (319427/1000000)⟩, ⟨289, true, (6214/15625)⟩, ⟨128, true, (377269/1000000)⟩, ⟨259, true, (351331/1000000)⟩, ⟨235, true, (399827/1000000)⟩, ⟨38, true, (329667/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [102, 101, 18], ⟨149, true, (32497/100000)⟩⟩, ⟨.polynomial 53, [14, 99, 20], ⟨158, true, (317849/1000000)⟩⟩, ⟨.polynomial 79, [7, 98], ⟨59, true, (57181/500000)⟩⟩, ⟨.polynomial 54, [56, 60], ⟨29, true, (138459/1000000)⟩⟩, ⟨.polynomial 56, [10, 89], ⟨234, true, (32537/250000)⟩⟩, ⟨.polynomial 80, [47, 69], ⟨345, true, (26829/200000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (173171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [104, 43, 30, 132, 14, 126, 117], ⟨368, true, (146709/1000000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (146709/1000000)⟩, ⟨135, false, (173171/200000)⟩, ⟨345, true, (26829/200000)⟩, ⟨234, true, (32537/250000)⟩, ⟨29, true, (138459/1000000)⟩, ⟨59, true, (57181/500000)⟩, ⟨158, true, (317849/1000000)⟩, ⟨149, true, (32497/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨368, true, (146709/1000000)⟩, ⟨135, false, (173171/200000)⟩, ⟨345, true, (26829/200000)⟩, ⟨234, true, (32537/250000)⟩, ⟨29, true, (138459/1000000)⟩, ⟨59, true, (57181/500000)⟩, ⟨158, true, (317849/1000000)⟩, ⟨149, true, (32497/100000)⟩, ⟨145, true, (73249/250000)⟩, ⟨356, true, (344233/1000000)⟩, ⟨349, true, (319427/1000000)⟩, ⟨289, true, (6214/15625)⟩, ⟨128, true, (377269/1000000)⟩, ⟨259, true, (351331/1000000)⟩, ⟨235, true, (399827/1000000)⟩, ⟨37, true, (181559/500000)⟩, ⟨34, true, (181207/500000)⟩, ⟨28, true, (146471/500000)⟩, ⟨168, true, (177327/1000000)⟩, ⟨157, true, (26749/250000)⟩, ⟨47, true, (125967/1000000)⟩, ⟨367, true, (158233/1000000)⟩, ⟨369, true, (133587/1000000)⟩, ⟨178, true, (117853/1000000)⟩, ⟨46, true, (103359/1000000)⟩, ⟨268, true, (53471/500000)⟩, ⟨129, true, (5017/40000)⟩, ⟨48, true, (4939/40000)⟩, ⟨14, true, (198221/1000000)⟩, ⟨57, true, (145659/1000000)⟩, ⟨347, true, (133427/1000000)⟩, ⟨148, true, (30051/250000)⟩, ⟨247, true, (131/625)⟩, ⟨489, true, (109563/1000000)⟩, ⟨248, true, (48359/500000)⟩, ⟨358, true, (63843/500000)⟩, ⟨56, true, (89781/500000)⟩, ⟨15, true, (118713/1000000)⟩, ⟨18, true, (34663/200000)⟩, ⟨568, true, (161007/500000)⟩, ⟨279, true, (77709/250000)⟩, ⟨127, true, (156771/500000)⟩, ⟨13, true, (151023/500000)⟩, ⟨35, true, (142347/200000)⟩, ⟨58, true, (193879/500000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨17, true, (68817/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 25, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 54, 55, 60, 63, 64, 66, 68, 69, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 25, 90, 93, 28, 88, 31], ⟨146, true, (194301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 26, 91, 94, 21, 33, 48], ⟨467, true, (120679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 27, 92, 95, 48, 43, 25], ⟨167, true, (38631/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 12, 39, 95, 30, 84, 78], ⟨468, true, (21/200)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 83, 33, 19, 31, 85, 79], ⟨478, true, (48121/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 5, 95, 97, 70, 40], ⟨356, false, (141953/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [70, 6, 96, 98, 43, 86, 12], ⟨156, true, (101661/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 83, 36, 27, 98, 14, 78], ⟨179, true, (8873/62500)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (8873/62500)⟩, ⟨156, true, (101661/500000)⟩, ⟨356, false, (141953/250000)⟩, ⟨478, true, (48121/500000)⟩, ⟨468, true, (21/200)⟩, ⟨167, true, (38631/250000)⟩, ⟨467, true, (120679/1000000)⟩, ⟨146, true, (194301/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 86, 93, 97, 48, 85, 0], ⟨679, true, (130733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 31, 92, 98, 103, 51, 100], ⟨16, true, (118901/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [55, 7, 94, 95, 13, 92, 40], ⟨346, true, (173711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 81, 32, 90, 54, 47], ⟨57, true, (72991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 82, 33, 91, 54, 49, 2], ⟨17, true, (148771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 32, 86, 89, 29, 56, 55], ⟨37, true, (381319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 33, 87, 90, 38, 50, 4], ⟨67, true, (59269/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 34, 88, 91, 42, 59, 53], ⟨78, true, (35089/200000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (35089/200000)⟩, ⟨67, true, (59269/500000)⟩, ⟨37, true, (381319/1000000)⟩, ⟨17, true, (148771/1000000)⟩, ⟨57, true, (72991/500000)⟩, ⟨346, true, (173711/1000000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨679, true, (130733/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [65, 35, 89, 92, 12, 55, 34], ⟨678, true, (15287/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [65, 9, 89, 90, 51, 29, 28], ⟨278, true, (39863/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [66, 10, 90, 91, 73, 44], ⟨279, false, (34063/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [67, 11, 91, 92, 101, 29], ⟨347, true, (133611/1000000)⟩⟩, ⟨.polynomial 58, [5, 90], ⟨35, true, (179597/250000)⟩⟩, ⟨.polynomial 59, [105, 19], ⟨249, true, (720529/1000000)⟩⟩, ⟨.polynomial 60, [115, 7, 106], ⟨27, true, (152269/500000)⟩⟩, ⟨.polynomial 61, [115, 13, 101], ⟨13, true, (304901/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (304901/1000000)⟩, ⟨27, true, (152269/500000)⟩, ⟨249, true, (720529/1000000)⟩, ⟨35, true, (179597/250000)⟩, ⟨347, true, (133611/1000000)⟩, ⟨279, false, (34063/62500)⟩, ⟨278, true, (39863/200000)⟩, ⟨678, true, (15287/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (304901/1000000)⟩, ⟨27, true, (152269/500000)⟩, ⟨249, true, (720529/1000000)⟩, ⟨35, true, (179597/250000)⟩, ⟨347, true, (133611/1000000)⟩, ⟨279, false, (34063/62500)⟩, ⟨278, true, (39863/200000)⟩, ⟨678, true, (15287/100000)⟩, ⟨78, true, (35089/200000)⟩, ⟨37, true, (381319/1000000)⟩, ⟨17, true, (148771/1000000)⟩, ⟨57, true, (72991/500000)⟩, ⟨346, true, (173711/1000000)⟩, ⟨679, true, (130733/1000000)⟩, ⟨179, true, (8873/62500)⟩, ⟨156, true, (101661/500000)⟩, ⟨356, false, (141953/250000)⟩, ⟨478, true, (48121/500000)⟩, ⟨468, true, (21/200)⟩, ⟨167, true, (38631/250000)⟩, ⟨467, true, (120679/1000000)⟩, ⟨146, true, (194301/1000000)⟩, ⟨368, true, (146709/1000000)⟩, ⟨135, false, (173171/200000)⟩, ⟨345, true, (26829/200000)⟩, ⟨234, true, (32537/250000)⟩, ⟨29, true, (138459/1000000)⟩, ⟨59, true, (57181/500000)⟩, ⟨145, true, (73249/250000)⟩, ⟨356, true, (344233/1000000)⟩, ⟨259, true, (351331/1000000)⟩, ⟨235, true, (399827/1000000)⟩, ⟨28, true, (146471/500000)⟩, ⟨489, true, (109563/1000000)⟩, ⟨15, true, (118713/1000000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 37, 38, 41, 57, 61, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [79, 77, 22], ⟨38, true, (332709/1000000)⟩⟩, ⟨.polynomial 82, [12, 9, 57], ⟨58, true, (414427/1000000)⟩⟩, ⟨.polynomial 0, [76, 74, 17], ⟨125, true, (194661/500000)⟩⟩, ⟨.polynomial 63, [76, 9, 59], ⟨258, true, (77063/200000)⟩⟩, ⟨.polynomial 65, [76, 75, 23], ⟨127, true, (85131/250000)⟩⟩, ⟨.polynomial 66, [76, 75, 18], ⟨279, true, (316733/1000000)⟩⟩, ⟨.polynomial 67, [10, 70, 65], ⟨349, true, (319611/1000000)⟩⟩, ⟨.polynomial 70, [70, 27, 64], ⟨456, true, (306679/1000000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (306679/1000000)⟩, ⟨349, true, (319611/1000000)⟩, ⟨279, true, (316733/1000000)⟩, ⟨127, true, (85131/250000)⟩, ⟨258, true, (77063/200000)⟩, ⟨125, true, (194661/500000)⟩, ⟨58, true, (414427/1000000)⟩, ⟨38, true, (332709/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 1, [68, 67, 22], ⟨149, true, (10249/31250)⟩⟩, ⟨.polynomial 71, [66, 65, 16], ⟨568, true, (33887/100000)⟩⟩, ⟨.polynomial 2, [10, 8, 9, 44, 62], ⟨18, true, (94861/500000)⟩⟩, ⟨.polynomial 3, [14, 89, 11, 38, 61], ⟨15, true, (121981/1000000)⟩⟩, ⟨.polynomial 4, [15, 89, 91, 10, 63], ⟨56, true, (46251/250000)⟩⟩, ⟨.polynomial 6, [16, 81, 12, 37, 66], ⟨358, true, (134183/1000000)⟩⟩, ⟨.polynomial 73, [39, 47, 16, 82, 54], ⟨248, true, (98477/1000000)⟩⟩, ⟨.polynomial 7, [0, 76, 17, 77, 60], ⟨489, true, (110387/1000000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (110387/1000000)⟩, ⟨248, true, (98477/1000000)⟩, ⟨358, true, (134183/1000000)⟩, ⟨56, true, (46251/250000)⟩, ⟨15, true, (121981/1000000)⟩, ⟨18, true, (94861/500000)⟩, ⟨568, true, (33887/100000)⟩, ⟨149, true, (10249/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [91, 75, 18, 76, 52], ⟨247, true, (210369/1000000)⟩⟩, ⟨.polynomial 9, [86, 79, 85, 45, 58], ⟨148, true, (30229/250000)⟩⟩, ⟨.polynomial 10, [87, 77, 11, 78, 54], ⟨347, true, (33411/250000)⟩⟩, ⟨.polynomial 12, [22, 76, 6, 85, 35], ⟨57, true, (147963/1000000)⟩⟩, ⟨.polynomial 14, [20, 11, 98, 89, 58], ⟨14, true, (25493/125000)⟩⟩, ⟨.polynomial 15, [20, 83, 19, 89, 60], ⟨48, true, (65467/500000)⟩⟩, ⟨.polynomial 16, [48, 13, 100, 24, 71], ⟨129, true, (134001/1000000)⟩⟩, ⟨.polynomial 74, [97, 22, 13, 105, 19, 102, 75], ⟨268, true, (22487/200000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (22487/200000)⟩, ⟨129, true, (134001/1000000)⟩, ⟨48, true, (65467/500000)⟩, ⟨14, true, (25493/125000)⟩, ⟨57, true, (147963/1000000)⟩, ⟨347, true, (33411/250000)⟩, ⟨148, true, (30229/250000)⟩, ⟨247, true, (210369/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [15, 56, 1, 2, 26, 13, 68], ⟨89, true, (142899/500000)⟩⟩, ⟨.polynomial 21, [99, 0, 95, 23, 55, 102, 79], ⟨569, true, (8827/50000)⟩⟩, ⟨.polynomial 24, [105, 22, 103, 57, 25, 100, 81], ⟨368, true, (75333/500000)⟩⟩, ⟨.polynomial 25, [87, 23, 44, 24, 9, 100, 72], ⟨178, true, (61267/500000)⟩⟩, ⟨.polynomial 26, [88, 58, 87, 25, 19, 101, 73], ⟨179, true, (144031/1000000)⟩⟩, ⟨.polynomial 83, [47, 55, 106, 31, 7, 99, 71], ⟨46, true, (53473/500000)⟩⟩, ⟨.polynomial 29, [21, 106, 7, 42, 32, 95, 74], ⟨369, true, (68953/500000)⟩⟩, ⟨.polynomial 30, [62, 91, 97, 106, 104, 100, 68], ⟨237, true, (43333/200000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (43333/200000)⟩, ⟨369, true, (68953/500000)⟩, ⟨46, true, (53473/500000)⟩, ⟨179, true, (144031/1000000)⟩, ⟨178, true, (61267/500000)⟩, ⟨368, true, (75333/500000)⟩, ⟨569, true, (8827/50000)⟩, ⟨89, true, (142899/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [61, 92, 89, 101, 98, 53, 69], ⟨367, true, (161547/1000000)⟩⟩, ⟨.polynomial 32, [36, 93, 21, 14, 33, 96, 56], ⟨47, true, (128737/1000000)⟩⟩, ⟨.polynomial 84, [37, 51, 20, 0, 33, 97, 82], ⟨347, true, (134673/1000000)⟩⟩, ⟨.polynomial 75, [32, 94, 30, 96, 108, 26, 78], ⟨157, true, (22451/200000)⟩⟩, ⟨.polynomial 35, [103, 113, 24, 9, 36, 26, 88], ⟨168, true, (185771/1000000)⟩⟩, ⟨.polynomial 36, [28, 13, 14, 55, 39, 0, 81], ⟨689, true, (210989/1000000)⟩⟩, ⟨.polynomial 76, [118, 115, 14], ⟨28, true, (59687/200000)⟩⟩, ⟨.polynomial 38, [118, 9, 51], ⟨34, true, (373657/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (373657/1000000)⟩, ⟨28, true, (59687/200000)⟩, ⟨689, true, (210989/1000000)⟩, ⟨168, true, (185771/1000000)⟩, ⟨157, true, (22451/200000)⟩, ⟨347, true, (134673/1000000)⟩, ⟨47, true, (128737/1000000)⟩, ⟨367, true, (161547/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (373657/1000000)⟩, ⟨28, true, (59687/200000)⟩, ⟨689, true, (210989/1000000)⟩, ⟨168, true, (185771/1000000)⟩, ⟨157, true, (22451/200000)⟩, ⟨347, true, (134673/1000000)⟩, ⟨47, true, (128737/1000000)⟩, ⟨367, true, (161547/1000000)⟩, ⟨237, true, (43333/200000)⟩, ⟨369, true, (68953/500000)⟩, ⟨46, true, (53473/500000)⟩, ⟨179, true, (144031/1000000)⟩, ⟨178, true, (61267/500000)⟩, ⟨368, true, (75333/500000)⟩, ⟨569, true, (8827/50000)⟩, ⟨268, true, (22487/200000)⟩, ⟨129, true, (134001/1000000)⟩, ⟨48, true, (65467/500000)⟩, ⟨14, true, (25493/125000)⟩, ⟨57, true, (147963/1000000)⟩, ⟨148, true, (30229/250000)⟩, ⟨247, true, (210369/1000000)⟩, ⟨489, true, (110387/1000000)⟩, ⟨248, true, (98477/1000000)⟩, ⟨358, true, (134183/1000000)⟩, ⟨56, true, (46251/250000)⟩, ⟨15, true, (121981/1000000)⟩, ⟨18, true, (94861/500000)⟩, ⟨568, true, (33887/100000)⟩, ⟨456, true, (306679/1000000)⟩, ⟨279, true, (316733/1000000)⟩, ⟨127, true, (85131/250000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨27, true, (152269/500000)⟩, ⟨35, true, (179597/250000)⟩, ⟨279, false, (34063/62500)⟩, ⟨78, true, (35089/200000)⟩, ⟨37, true, (381319/1000000)⟩, ⟨17, true, (148771/1000000)⟩, ⟨356, false, (141953/250000)⟩, ⟨478, true, (48121/500000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 40, 41, 43, 45, 48, 49, 50, 56, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [85, 83, 13], ⟨38, true, (168333/500000)⟩⟩, ⟨.polynomial 41, [20, 37, 63], ⟨58, true, (52051/125000)⟩⟩, ⟨.polynomial 42, [10, 81, 74], ⟨235, true, (80533/200000)⟩⟩, ⟨.polynomial 45, [83, 79, 17], ⟨259, true, (18127/50000)⟩⟩, ⟨.polynomial 47, [82, 19, 7], ⟨128, true, (195603/500000)⟩⟩, ⟨.polynomial 49, [20, 81, 7], ⟨289, true, (52053/125000)⟩⟩, ⟨.polynomial 51, [78, 13, 69], ⟨356, true, (347547/1000000)⟩⟩, ⟨.polynomial 78, [76, 73, 11], ⟨145, true, (59651/200000)⟩⟩]
def state27 : List Endpoint := [⟨145, true, (59651/200000)⟩, ⟨356, true, (347547/1000000)⟩, ⟨289, true, (52053/125000)⟩, ⟨128, true, (195603/500000)⟩, ⟨259, true, (18127/50000)⟩, ⟨235, true, (80533/200000)⟩, ⟨58, true, (52051/125000)⟩, ⟨38, true, (168333/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [74, 73, 19], ⟨149, true, (330031/1000000)⟩⟩, ⟨.polynomial 53, [13, 71, 21], ⟨158, true, (327789/1000000)⟩⟩, ⟨.polynomial 79, [6, 71], ⟨59, true, (118011/1000000)⟩⟩, ⟨.polynomial 54, [44, 46], ⟨29, true, (142293/1000000)⟩⟩, ⟨.polynomial 56, [9, 63], ⟨234, true, (2048/15625)⟩⟩, ⟨.polynomial 80, [42, 52], ⟨345, true, (68229/500000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (431771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 30, 98, 101, 33, 96, 35], ⟨146, true, (49171/250000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (49171/250000)⟩, ⟨135, false, (431771/500000)⟩, ⟨345, true, (68229/500000)⟩, ⟨234, true, (2048/15625)⟩, ⟨29, true, (142293/1000000)⟩, ⟨59, true, (118011/1000000)⟩, ⟨158, true, (327789/1000000)⟩, ⟨149, true, (330031/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 31, 99, 102, 22, 37, 56], ⟨467, true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 32, 100, 103, 55, 48, 29], ⟨167, true, (20557/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 11, 43, 103, 35, 92, 86], ⟨468, true, (1351/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 91, 38, 56, 36, 93, 87], ⟨478, true, (19407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [77, 33, 103, 105, 54, 18], ⟨56, true, (185327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 34, 104, 106, 79, 45], ⟨356, false, (566751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 35, 105, 107, 48, 95, 12], ⟨156, true, (103573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 94, 101, 105, 53, 93, 34], ⟨679, true, (131859/1000000)⟩⟩]
def state29 : List Endpoint := [⟨679, true, (131859/1000000)⟩, ⟨156, true, (103573/500000)⟩, ⟨356, false, (566751/1000000)⟩, ⟨56, true, (185327/1000000)⟩, ⟨478, true, (19407/200000)⟩, ⟨468, true, (1351/12500)⟩, ⟨167, true, (20557/125000)⟩, ⟨467, true, (121997/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [76, 33, 100, 106, 111, 56, 108], ⟨16, true, (23851/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [66, 7, 102, 103, 12, 100, 30], ⟨346, true, (174551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 89, 33, 98, 60, 5], ⟨57, true, (148293/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 90, 34, 99, 59, 53, 2], ⟨17, true, (30099/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 32, 94, 97, 28, 62, 60], ⟨37, true, (193521/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 33, 95, 98, 39, 8, 4], ⟨67, true, (2439/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [73, 34, 96, 99, 47, 28, 57], ⟨78, true, (187891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [74, 35, 97, 100, 12, 59, 34], ⟨678, true, (159117/1000000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (159117/1000000)⟩, ⟨78, true, (187891/1000000)⟩, ⟨67, true, (2439/20000)⟩, ⟨37, true, (193521/500000)⟩, ⟨17, true, (30099/200000)⟩, ⟨57, true, (148293/1000000)⟩, ⟨346, true, (174551/1000000)⟩, ⟨16, true, (23851/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨678, true, (159117/1000000)⟩, ⟨78, true, (187891/1000000)⟩, ⟨67, true, (2439/20000)⟩, ⟨37, true, (193521/500000)⟩, ⟨17, true, (30099/200000)⟩, ⟨57, true, (148293/1000000)⟩, ⟨346, true, (174551/1000000)⟩, ⟨16, true, (23851/200000)⟩, ⟨679, true, (131859/1000000)⟩, ⟨156, true, (103573/500000)⟩, ⟨356, false, (566751/1000000)⟩, ⟨478, true, (19407/200000)⟩, ⟨468, true, (1351/12500)⟩, ⟨167, true, (20557/125000)⟩, ⟨467, true, (121997/1000000)⟩, ⟨146, true, (49171/250000)⟩, ⟨135, false, (431771/500000)⟩, ⟨345, true, (68229/500000)⟩, ⟨234, true, (2048/15625)⟩, ⟨29, true, (142293/1000000)⟩, ⟨59, true, (118011/1000000)⟩, ⟨149, true, (330031/1000000)⟩, ⟨145, true, (59651/200000)⟩, ⟨356, true, (347547/1000000)⟩, ⟨289, true, (52053/125000)⟩, ⟨128, true, (195603/500000)⟩, ⟨259, true, (18127/50000)⟩, ⟨235, true, (80533/200000)⟩, ⟨38, true, (168333/500000)⟩, ⟨28, true, (59687/200000)⟩, ⟨347, true, (134673/1000000)⟩, ⟨179, true, (144031/1000000)⟩, ⟨129, true, (134001/1000000)⟩, ⟨489, true, (110387/1000000)⟩, ⟨248, true, (98477/1000000)⟩, ⟨15, true, (121981/1000000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 33, 37, 43, 48, 54, 55, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [37, 31, 59, 60, 34, 25, 24], ⟨278, true, (206217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [38, 32, 60, 61, 45, 33], ⟨279, false, (108699/200000)⟩⟩, ⟨.polynomial 58, [4, 59], ⟨35, true, (3609/5000)⟩⟩, ⟨.polynomial 59, [73, 17], ⟨249, true, (721847/1000000)⟩⟩, ⟨.polynomial 60, [83, 6, 74], ⟨27, true, (6159/20000)⟩⟩, ⟨.polynomial 61, [83, 12, 69], ⟨13, true, (61051/200000)⟩⟩, ⟨.polynomial 82, [11, 7, 62], ⟨58, true, (6706/15625)⟩⟩, ⟨.polynomial 0, [80, 78, 16], ⟨125, true, (196573/500000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (196573/500000)⟩, ⟨58, true, (6706/15625)⟩, ⟨13, true, (61051/200000)⟩, ⟨27, true, (6159/20000)⟩, ⟨249, true, (721847/1000000)⟩, ⟨35, true, (3609/5000)⟩, ⟨279, false, (108699/200000)⟩, ⟨278, true, (206217/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [80, 7, 64], ⟨258, true, (392217/1000000)⟩⟩, ⟨.polynomial 65, [80, 79, 22], ⟨127, true, (43807/125000)⟩⟩, ⟨.polynomial 66, [80, 79, 18], ⟨279, true, (317859/1000000)⟩⟩, ⟨.polynomial 70, [74, 25, 68], ⟨456, true, (307997/1000000)⟩⟩, ⟨.polynomial 71, [69, 68, 12], ⟨568, true, (345117/1000000)⟩⟩, ⟨.polynomial 2, [7, 6, 41, 48, 65], ⟨18, true, (196839/1000000)⟩⟩, ⟨.polynomial 3, [11, 91, 8, 34, 64], ⟨15, true, (61873/500000)⟩⟩, ⟨.polynomial 4, [12, 91, 93, 8, 66], ⟨56, true, (187971/1000000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (187971/1000000)⟩, ⟨15, true, (61873/500000)⟩, ⟨18, true, (196839/1000000)⟩, ⟨568, true, (345117/1000000)⟩, ⟨456, true, (307997/1000000)⟩, ⟨279, true, (317859/1000000)⟩, ⟨127, true, (43807/125000)⟩, ⟨258, true, (392217/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [13, 83, 44, 33, 69], ⟨358, true, (68071/500000)⟩⟩, ⟨.polynomial 73, [35, 50, 13, 84, 58], ⟨248, true, (98879/1000000)⟩⟩, ⟨.polynomial 7, [0, 79, 14, 80, 64], ⟨489, true, (110619/1000000)⟩⟩, ⟨.polynomial 8, [93, 78, 15, 79, 56], ⟨247, true, (210601/1000000)⟩⟩, ⟨.polynomial 9, [88, 82, 87, 42, 62], ⟨148, true, (60893/500000)⟩⟩, ⟨.polynomial 12, [18, 78, 5, 86, 31], ⟨57, true, (149287/1000000)⟩⟩, ⟨.polynomial 14, [16, 43, 99, 90, 61], ⟨14, true, (8201/40000)⟩⟩, ⟨.polynomial 15, [51, 85, 16, 90, 63], ⟨48, true, (67107/500000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (67107/500000)⟩, ⟨14, true, (8201/40000)⟩, ⟨57, true, (149287/1000000)⟩, ⟨148, true, (60893/500000)⟩, ⟨247, true, (210601/1000000)⟩, ⟨489, true, (110619/1000000)⟩, ⟨248, true, (98879/1000000)⟩, ⟨358, true, (68071/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 16, [43, 45, 101, 20, 73], ⟨129, true, (33999/250000)⟩⟩, ⟨.polynomial 74, [98, 53, 12, 106, 16, 103, 77], ⟨268, true, (57127/500000)⟩⟩, ⟨.polynomial 20, [47, 55, 1, 2, 22, 12, 71], ⟨89, true, (73879/250000)⟩⟩, ⟨.polynomial 21, [100, 0, 96, 20, 53, 103, 81], ⟨569, true, (18253/100000)⟩⟩, ⟨.polynomial 22, [98, 1, 17, 104, 97, 29, 82], ⟨679, true, (3363/25000)⟩⟩, ⟨.polynomial 24, [107, 20, 105, 56, 57, 102, 84], ⟨368, true, (2383/15625)⟩⟩, ⟨.polynomial 25, [90, 21, 41, 22, 9, 102, 76], ⟨178, true, (62283/500000)⟩⟩, ⟨.polynomial 26, [91, 57, 90, 23, 52, 103, 77], ⟨179, true, (29267/200000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (29267/200000)⟩, ⟨178, true, (62283/500000)⟩, ⟨368, true, (2383/15625)⟩, ⟨679, true, (3363/25000)⟩, ⟨569, true, (18253/100000)⟩, ⟨89, true, (73879/250000)⟩, ⟨268, true, (57127/500000)⟩, ⟨129, true, (33999/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 83, [44, 51, 108, 28, 8, 101, 75], ⟨46, true, (108393/1000000)⟩⟩, ⟨.polynomial 29, [54, 108, 8, 39, 29, 97, 78], ⟨369, true, (138791/1000000)⟩⟩, ⟨.polynomial 30, [61, 94, 99, 108, 106, 102, 72], ⟨237, true, (108567/500000)⟩⟩, ⟨.polynomial 31, [58, 95, 92, 103, 100, 50, 73], ⟨367, true, (162489/1000000)⟩⟩, ⟨.polynomial 32, [33, 96, 21, 66, 30, 99, 52], ⟨47, true, (32477/250000)⟩⟩, ⟨.polynomial 84, [34, 48, 20, 0, 65, 100, 85], ⟨347, true, (136601/1000000)⟩⟩, ⟨.polynomial 75, [30, 97, 28, 99, 110, 59, 82], ⟨157, true, (113933/1000000)⟩⟩, ⟨.polynomial 35, [105, 115, 24, 9, 33, 26, 91], ⟨168, true, (37731/200000)⟩⟩]
def state35 : List Endpoint := [⟨168, true, (37731/200000)⟩, ⟨157, true, (113933/1000000)⟩, ⟨347, true, (136601/1000000)⟩, ⟨47, true, (32477/250000)⟩, ⟨367, true, (162489/1000000)⟩, ⟨237, true, (108567/500000)⟩, ⟨369, true, (138791/1000000)⟩, ⟨46, true, (108393/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨168, true, (37731/200000)⟩, ⟨157, true, (113933/1000000)⟩, ⟨347, true, (136601/1000000)⟩, ⟨47, true, (32477/250000)⟩, ⟨367, true, (162489/1000000)⟩, ⟨237, true, (108567/500000)⟩, ⟨369, true, (138791/1000000)⟩, ⟨46, true, (108393/1000000)⟩, ⟨179, true, (29267/200000)⟩, ⟨178, true, (62283/500000)⟩, ⟨368, true, (2383/15625)⟩, ⟨679, true, (3363/25000)⟩, ⟨569, true, (18253/100000)⟩, ⟨268, true, (57127/500000)⟩, ⟨129, true, (33999/250000)⟩, ⟨48, true, (67107/500000)⟩, ⟨14, true, (8201/40000)⟩, ⟨57, true, (149287/1000000)⟩, ⟨148, true, (60893/500000)⟩, ⟨247, true, (210601/1000000)⟩, ⟨489, true, (110619/1000000)⟩, ⟨248, true, (98879/1000000)⟩, ⟨358, true, (68071/500000)⟩, ⟨56, true, (187971/1000000)⟩, ⟨15, true, (61873/500000)⟩, ⟨18, true, (196839/1000000)⟩, ⟨568, true, (345117/1000000)⟩, ⟨456, true, (307997/1000000)⟩, ⟨127, true, (43807/125000)⟩, ⟨13, true, (61051/200000)⟩, ⟨27, true, (6159/20000)⟩, ⟨249, true, (721847/1000000)⟩, ⟨35, true, (3609/5000)⟩, ⟨279, false, (108699/200000)⟩, ⟨78, true, (187891/1000000)⟩, ⟨37, true, (193521/500000)⟩, ⟨17, true, (30099/200000)⟩, ⟨346, true, (174551/1000000)⟩, ⟨356, false, (566751/1000000)⟩, ⟨478, true, (19407/200000)⟩, ⟨468, true, (1351/12500)⟩, ⟨149, true, (330031/1000000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 37, 38, 41, 43, 44, 46, 50, 51, 52, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [41, 13, 14, 40, 31, 0, 51], ⟨689, true, (215313/1000000)⟩⟩, ⟨.polynomial 76, [86, 83, 14], ⟨28, true, (150127/500000)⟩⟩, ⟨.polynomial 38, [86, 9, 39], ⟨34, true, (46993/125000)⟩⟩, ⟨.polynomial 40, [87, 85, 13], ⟨38, true, (21157/62500)⟩⟩, ⟨.polynomial 41, [21, 38, 66], ⟨58, true, (215089/500000)⟩⟩, ⟨.polynomial 42, [10, 83, 76], ⟨235, true, (201567/500000)⟩⟩, ⟨.polynomial 45, [85, 81, 18], ⟨259, true, (36853/100000)⟩⟩, ⟨.polynomial 47, [84, 20, 7], ⟨128, true, (395909/1000000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (395909/1000000)⟩, ⟨259, true, (36853/100000)⟩, ⟨235, true, (201567/500000)⟩, ⟨58, true, (215089/500000)⟩, ⟨38, true, (21157/62500)⟩, ⟨34, true, (46993/125000)⟩, ⟨28, true, (150127/500000)⟩, ⟨689, true, (215313/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [84, 83, 19], ⟨279, true, (8013/25000)⟩⟩, ⟨.polynomial 49, [22, 84, 8], ⟨289, true, (422567/1000000)⟩⟩, ⟨.polynomial 51, [81, 14, 73], ⟨356, true, (348489/1000000)⟩⟩, ⟨.polynomial 78, [80, 77, 12], ⟨145, true, (299933/1000000)⟩⟩, ⟨.polynomial 52, [78, 77, 20], ⟨149, true, (66467/200000)⟩⟩, ⟨.polynomial 53, [14, 75, 22], ⟨158, true, (331499/1000000)⟩⟩, ⟨.polynomial 79, [7, 75], ⟨59, true, (119961/1000000)⟩⟩, ⟨.polynomial 54, [45, 48], ⟨29, true, (144343/1000000)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (144343/1000000)⟩, ⟨59, true, (119961/1000000)⟩, ⟨158, true, (331499/1000000)⟩, ⟨149, true, (66467/200000)⟩, ⟨145, true, (299933/1000000)⟩, ⟨356, true, (348489/1000000)⟩, ⟨289, true, (422567/1000000)⟩, ⟨279, true, (8013/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [10, 68], ⟨234, true, (5249/40000)⟩⟩, ⟨.polynomial 80, [44, 55], ⟨345, true, (137363/1000000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (862637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 32, 101, 104, 35, 99, 37], ⟨146, true, (7909/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 33, 102, 105, 23, 39, 59], ⟨467, true, (122881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 34, 103, 106, 57, 49, 30], ⟨167, true, (167837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 11, 45, 106, 37, 95, 90], ⟨468, true, (109429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 94, 40, 58, 38, 96, 91], ⟨478, true, (12173/125000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (12173/125000)⟩, ⟨468, true, (109429/1000000)⟩, ⟨167, true, (167837/1000000)⟩, ⟨467, true, (122881/1000000)⟩, ⟨146, true, (7909/40000)⟩, ⟨135, false, (862637/1000000)⟩, ⟨345, true, (137363/1000000)⟩, ⟨234, true, (5249/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 34, 106, 108, 56, 19], ⟨56, true, (188133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 35, 107, 109, 83, 47], ⟨356, false, (566431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 36, 108, 110, 50, 98, 12], ⟨156, true, (10447/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 33, 102, 108, 113, 56, 110], ⟨16, true, (119299/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [70, 6, 104, 105, 11, 102, 30], ⟨346, true, (174931/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 92, 33, 100, 61, 4], ⟨57, true, (74699/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 93, 34, 101, 59, 54, 2], ⟨17, true, (75553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 32, 97, 100, 28, 63, 60], ⟨37, true, (388499/1000000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (388499/1000000)⟩, ⟨17, true, (75553/500000)⟩, ⟨57, true, (74699/500000)⟩, ⟨346, true, (174931/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨156, true, (10447/50000)⟩, ⟨356, false, (566431/1000000)⟩, ⟨56, true, (188133/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨37, true, (388499/1000000)⟩, ⟨17, true, (75553/500000)⟩, ⟨57, true, (74699/500000)⟩, ⟨346, true, (174931/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨156, true, (10447/50000)⟩, ⟨356, false, (566431/1000000)⟩, ⟨56, true, (188133/1000000)⟩, ⟨478, true, (12173/125000)⟩, ⟨468, true, (109429/1000000)⟩, ⟨167, true, (167837/1000000)⟩, ⟨467, true, (122881/1000000)⟩, ⟨146, true, (7909/40000)⟩, ⟨135, false, (862637/1000000)⟩, ⟨345, true, (137363/1000000)⟩, ⟨234, true, (5249/40000)⟩, ⟨29, true, (144343/1000000)⟩, ⟨59, true, (119961/1000000)⟩, ⟨149, true, (66467/200000)⟩, ⟨145, true, (299933/1000000)⟩, ⟨356, true, (348489/1000000)⟩, ⟨289, true, (422567/1000000)⟩, ⟨279, true, (8013/25000)⟩, ⟨128, true, (395909/1000000)⟩, ⟨259, true, (36853/100000)⟩, ⟨235, true, (201567/500000)⟩, ⟨58, true, (215089/500000)⟩, ⟨38, true, (21157/62500)⟩, ⟨28, true, (150127/500000)⟩, ⟨168, true, (37731/200000)⟩, ⟨157, true, (113933/1000000)⟩, ⟨347, true, (136601/1000000)⟩, ⟨46, true, (108393/1000000)⟩, ⟨179, true, (29267/200000)⟩, ⟨129, true, (33999/250000)⟩, ⟨48, true, (67107/500000)⟩, ⟨489, true, (110619/1000000)⟩, ⟨248, true, (98879/1000000)⟩, ⟨15, true, (61873/500000)⟩, ⟨18, true, (196839/1000000)⟩, ⟨568, true, (345117/1000000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 39, 40, 46, 47, 52, 53, 56, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 30, 65, 68, 32, 7, 4], ⟨67, true, (12339/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [44, 31, 66, 69, 36, 27, 40], ⟨78, true, (193541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 32, 67, 70, 11, 42, 31], ⟨678, true, (16153/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [45, 36, 67, 68, 40, 26, 24], ⟨278, true, (20839/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [46, 37, 68, 69, 53, 38], ⟨279, false, (543143/1000000)⟩⟩, ⟨.polynomial 58, [4, 67], ⟨35, true, (18081/25000)⟩⟩, ⟨.polynomial 59, [81, 17], ⟨249, true, (722731/1000000)⟩⟩, ⟨.polynomial 60, [91, 6, 82], ⟨27, true, (30939/100000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (30939/100000)⟩, ⟨249, true, (722731/1000000)⟩, ⟨35, true, (18081/25000)⟩, ⟨279, false, (543143/1000000)⟩, ⟨278, true, (20839/100000)⟩, ⟨678, true, (16153/100000)⟩, ⟨78, true, (193541/1000000)⟩, ⟨67, true, (12339/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [91, 12, 77], ⟨13, true, (305299/1000000)⟩⟩, ⟨.polynomial 82, [11, 7, 70], ⟨58, true, (435939/1000000)⟩⟩, ⟨.polynomial 0, [88, 86, 15], ⟨125, true, (19747/50000)⟩⟩, ⟨.polynomial 63, [88, 7, 72], ⟨258, true, (39439/100000)⟩⟩, ⟨.polynomial 65, [88, 87, 22], ⟨127, true, (353837/1000000)⟩⟩, ⟨.polynomial 70, [81, 24, 75], ⟨456, true, (308881/1000000)⟩⟩, ⟨.polynomial 71, [76, 75, 11], ⟨568, true, (34753/100000)⟩⟩, ⟨.polynomial 2, [6, 5, 42, 53, 72], ⟨18, true, (1251/6250)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (1251/6250)⟩, ⟨568, true, (34753/100000)⟩, ⟨456, true, (308881/1000000)⟩, ⟨127, true, (353837/1000000)⟩, ⟨258, true, (39439/100000)⟩, ⟨125, true, (19747/50000)⟩, ⟨58, true, (435939/1000000)⟩, ⟨13, true, (305299/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [10, 98, 7, 33, 71], ⟨15, true, (124627/1000000)⟩⟩, ⟨.polynomial 4, [11, 98, 100, 7, 73], ⟨56, true, (189309/1000000)⟩⟩, ⟨.polynomial 6, [12, 90, 45, 32, 76], ⟨358, true, (8561/62500)⟩⟩, ⟨.polynomial 73, [34, 55, 12, 91, 65], ⟨248, true, (24759/250000)⟩⟩, ⟨.polynomial 7, [0, 86, 13, 87, 71], ⟨489, true, (110759/1000000)⟩⟩, ⟨.polynomial 8, [100, 85, 14, 86, 63], ⟨247, true, (210757/1000000)⟩⟩, ⟨.polynomial 9, [95, 89, 94, 41, 69], ⟨148, true, (7629/62500)⟩⟩, ⟨.polynomial 12, [17, 85, 5, 93, 29], ⟨57, true, (149827/1000000)⟩⟩]
def state42 : List Endpoint := [⟨57, true, (149827/1000000)⟩, ⟨148, true, (7629/62500)⟩, ⟨247, true, (210757/1000000)⟩, ⟨489, true, (110759/1000000)⟩, ⟨248, true, (24759/250000)⟩, ⟨358, true, (8561/62500)⟩, ⟨56, true, (189309/1000000)⟩, ⟨15, true, (124627/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 14, [15, 42, 106, 97, 68], ⟨14, true, (41213/200000)⟩⟩, ⟨.polynomial 15, [52, 92, 15, 97, 70], ⟨48, true, (135721/1000000)⟩⟩, ⟨.polynomial 16, [42, 44, 108, 19, 80], ⟨129, true, (137297/1000000)⟩⟩, ⟨.polynomial 74, [105, 54, 12, 113, 15, 110, 84], ⟨268, true, (114939/1000000)⟩⟩, ⟨.polynomial 20, [46, 56, 1, 2, 21, 12, 78], ⟨89, true, (150183/500000)⟩⟩, ⟨.polynomial 21, [107, 0, 103, 19, 53, 110, 88], ⟨569, true, (46371/250000)⟩⟩, ⟨.polynomial 22, [105, 1, 52, 111, 104, 28, 89], ⟨679, true, (136729/1000000)⟩⟩, ⟨.polynomial 24, [114, 19, 112, 56, 58, 109, 91], ⟨368, true, (153117/1000000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (153117/1000000)⟩, ⟨679, true, (136729/1000000)⟩, ⟨569, true, (46371/250000)⟩, ⟨89, true, (150183/500000)⟩, ⟨268, true, (114939/1000000)⟩, ⟨129, true, (137297/1000000)⟩, ⟨48, true, (135721/1000000)⟩, ⟨14, true, (41213/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [97, 20, 40, 21, 9, 109, 83], ⟨178, true, (125349/1000000)⟩⟩, ⟨.polynomial 26, [98, 57, 97, 22, 51, 110, 84], ⟨179, true, (29539/200000)⟩⟩, ⟨.polynomial 83, [43, 50, 115, 27, 8, 108, 82], ⟨46, true, (54561/500000)⟩⟩, ⟨.polynomial 29, [53, 115, 8, 38, 28, 104, 85], ⟨369, true, (139449/1000000)⟩⟩, ⟨.polynomial 30, [61, 101, 106, 115, 113, 109, 79], ⟨237, true, (54303/250000)⟩⟩, ⟨.polynomial 31, [57, 102, 99, 110, 107, 49, 80], ⟨367, true, (162817/1000000)⟩⟩, ⟨.polynomial 32, [32, 103, 21, 69, 29, 106, 51], ⟨47, true, (6531/50000)⟩⟩, ⟨.polynomial 84, [33, 47, 20, 0, 66, 107, 92], ⟨347, true, (27497/200000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (27497/200000)⟩, ⟨47, true, (6531/50000)⟩, ⟨367, true, (162817/1000000)⟩, ⟨237, true, (54303/250000)⟩, ⟨369, true, (139449/1000000)⟩, ⟨46, true, (54561/500000)⟩, ⟨179, true, (29539/200000)⟩, ⟨178, true, (125349/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨347, true, (27497/200000)⟩, ⟨47, true, (6531/50000)⟩, ⟨367, true, (162817/1000000)⟩, ⟨237, true, (54303/250000)⟩, ⟨369, true, (139449/1000000)⟩, ⟨46, true, (54561/500000)⟩, ⟨179, true, (29539/200000)⟩, ⟨178, true, (125349/1000000)⟩, ⟨368, true, (153117/1000000)⟩, ⟨679, true, (136729/1000000)⟩, ⟨569, true, (46371/250000)⟩, ⟨268, true, (114939/1000000)⟩, ⟨129, true, (137297/1000000)⟩, ⟨48, true, (135721/1000000)⟩, ⟨14, true, (41213/200000)⟩, ⟨57, true, (149827/1000000)⟩, ⟨148, true, (7629/62500)⟩, ⟨247, true, (210757/1000000)⟩, ⟨489, true, (110759/1000000)⟩, ⟨248, true, (24759/250000)⟩, ⟨358, true, (8561/62500)⟩, ⟨56, true, (189309/1000000)⟩, ⟨15, true, (124627/1000000)⟩, ⟨18, true, (1251/6250)⟩, ⟨568, true, (34753/100000)⟩, ⟨456, true, (308881/1000000)⟩, ⟨127, true, (353837/1000000)⟩, ⟨125, true, (19747/50000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨27, true, (30939/100000)⟩, ⟨249, true, (722731/1000000)⟩, ⟨35, true, (18081/25000)⟩, ⟨279, false, (543143/1000000)⟩, ⟨78, true, (193541/1000000)⟩, ⟨37, true, (388499/1000000)⟩, ⟨17, true, (75553/500000)⟩, ⟨346, true, (174931/1000000)⟩, ⟨356, false, (566431/1000000)⟩, ⟨478, true, (12173/125000)⟩, ⟨468, true, (109429/1000000)⟩, ⟨149, true, (66467/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 38, 40, 41, 43, 46, 48, 49, 58, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [27, 64, 26, 66, 77, 40, 49], ⟨157, true, (114727/1000000)⟩⟩, ⟨.polynomial 35, [72, 82, 23, 9, 29, 25, 58], ⟨168, true, (37951/200000)⟩⟩, ⟨.polynomial 36, [42, 13, 14, 41, 32, 0, 52], ⟨689, true, (3396/15625)⟩⟩, ⟨.polynomial 76, [87, 84, 14], ⟨28, true, (300939/1000000)⟩⟩, ⟨.polynomial 38, [87, 9, 40], ⟨34, true, (377053/1000000)⟩⟩, ⟨.polynomial 40, [88, 86, 13], ⟨38, true, (339117/1000000)⟩⟩, ⟨.polynomial 41, [21, 39, 67], ⟨58, true, (27273/62500)⟩⟩, ⟨.polynomial 42, [10, 84, 77], ⟨235, true, (100803/250000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (100803/250000)⟩, ⟨58, true, (27273/62500)⟩, ⟨38, true, (339117/1000000)⟩, ⟨34, true, (377053/1000000)⟩, ⟨28, true, (300939/1000000)⟩, ⟨689, true, (3396/15625)⟩, ⟨168, true, (37951/200000)⟩, ⟨157, true, (114727/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [86, 82, 18], ⟨259, true, (92871/250000)⟩⟩, ⟨.polynomial 47, [85, 20, 7], ⟨128, true, (198847/500000)⟩⟩, ⟨.polynomial 48, [85, 84, 19], ⟨279, true, (322729/1000000)⟩⟩, ⟨.polynomial 49, [22, 85, 8], ⟨289, true, (425283/1000000)⟩⟩, ⟨.polynomial 51, [82, 14, 74], ⟨356, true, (348817/1000000)⟩⟩, ⟨.polynomial 78, [81, 78, 12], ⟨145, true, (300727/1000000)⟩⟩, ⟨.polynomial 52, [79, 78, 20], ⟨149, true, (66739/200000)⟩⟩, ⟨.polynomial 53, [14, 76, 22], ⟨158, true, (83269/250000)⟩⟩]
def state46 : List Endpoint := [⟨158, true, (83269/250000)⟩, ⟨149, true, (66739/200000)⟩, ⟨145, true, (300727/1000000)⟩, ⟨356, true, (348817/1000000)⟩, ⟨289, true, (425283/1000000)⟩, ⟨279, true, (322729/1000000)⟩, ⟨128, true, (198847/500000)⟩, ⟨259, true, (92871/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 79, [7, 76], ⟨59, true, (60461/500000)⟩⟩, ⟨.polynomial 54, [46, 49], ⟨29, true, (1161/8000)⟩⟩, ⟨.polynomial 56, [10, 69], ⟨234, true, (21/160)⟩⟩, ⟨.polynomial 80, [44, 56], ⟨345, true, (68927/500000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (431073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 32, 102, 105, 35, 100, 37], ⟨146, true, (198217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 33, 103, 106, 23, 39, 60], ⟨467, true, (123313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 34, 104, 107, 58, 49, 30], ⟨167, true, (42263/250000)⟩⟩]
def state47 : List Endpoint := [⟨167, true, (42263/250000)⟩, ⟨467, true, (123313/1000000)⟩, ⟨146, true, (198217/1000000)⟩, ⟨135, false, (431073/500000)⟩, ⟨345, true, (68927/500000)⟩, ⟨234, true, (21/160)⟩, ⟨29, true, (1161/8000)⟩, ⟨59, true, (60461/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 11, 45, 107, 37, 96, 91], ⟨468, true, (55023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 95, 40, 59, 38, 97, 92], ⟨478, true, (12193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [82, 34, 107, 109, 57, 19], ⟨56, true, (189379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [83, 35, 108, 110, 84, 47], ⟨356, false, (113259/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 36, 109, 111, 50, 99, 12], ⟨156, true, (209791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 33, 103, 109, 114, 57, 111], ⟨16, true, (23861/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [71, 6, 105, 106, 11, 103, 30], ⟨346, true, (175073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 93, 33, 101, 62, 4], ⟨57, true, (1199/8000)⟩⟩]
def state48 : List Endpoint := [⟨57, true, (1199/8000)⟩, ⟨346, true, (175073/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨156, true, (209791/1000000)⟩, ⟨356, false, (113259/200000)⟩, ⟨56, true, (189379/1000000)⟩, ⟨478, true, (12193/125000)⟩, ⟨468, true, (55023/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 94, 34, 102, 60, 54, 2], ⟨17, true, (7569/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 32, 98, 101, 28, 64, 61], ⟨37, true, (389091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 33, 99, 102, 39, 7, 4], ⟨67, true, (24817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [78, 34, 100, 103, 48, 28, 58], ⟨78, true, (196123/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [79, 35, 101, 104, 11, 60, 34], ⟨678, true, (40631/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [79, 43, 101, 102, 56, 27, 25], ⟨278, true, (104643/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [80, 44, 102, 103, 87, 50], ⟨279, false, (271457/500000)⟩⟩, ⟨.polynomial 58, [4, 101], ⟨35, true, (144787/200000)⟩⟩]
def state49 : List Endpoint := [⟨35, true, (144787/200000)⟩, ⟨279, false, (271457/500000)⟩, ⟨278, true, (104643/500000)⟩, ⟨678, true, (40631/250000)⟩, ⟨78, true, (196123/1000000)⟩, ⟨67, true, (24817/200000)⟩, ⟨37, true, (389091/1000000)⟩, ⟨17, true, (7569/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨35, true, (144787/200000)⟩, ⟨279, false, (271457/500000)⟩, ⟨278, true, (104643/500000)⟩, ⟨678, true, (40631/250000)⟩, ⟨78, true, (196123/1000000)⟩, ⟨67, true, (24817/200000)⟩, ⟨37, true, (389091/1000000)⟩, ⟨17, true, (7569/50000)⟩, ⟨57, true, (1199/8000)⟩, ⟨346, true, (175073/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨156, true, (209791/1000000)⟩, ⟨356, false, (113259/200000)⟩, ⟨478, true, (12193/125000)⟩, ⟨468, true, (55023/500000)⟩, ⟨167, true, (42263/250000)⟩, ⟨467, true, (123313/1000000)⟩, ⟨146, true, (198217/1000000)⟩, ⟨135, false, (431073/500000)⟩, ⟨345, true, (68927/500000)⟩, ⟨234, true, (21/160)⟩, ⟨29, true, (1161/8000)⟩, ⟨59, true, (60461/500000)⟩, ⟨149, true, (66739/200000)⟩, ⟨145, true, (300727/1000000)⟩, ⟨356, true, (348817/1000000)⟩, ⟨279, true, (322729/1000000)⟩, ⟨259, true, (92871/250000)⟩, ⟨235, true, (100803/250000)⟩, ⟨38, true, (339117/1000000)⟩, ⟨28, true, (300939/1000000)⟩, ⟨347, true, (27497/200000)⟩, ⟨489, true, (110759/1000000)⟩, ⟨15, true, (124627/1000000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 32, 34, 36, 40, 58, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 59, [67, 16], ⟨249, true, (723163/1000000)⟩⟩, ⟨.polynomial 60, [77, 6, 68], ⟨27, true, (62017/200000)⟩⟩, ⟨.polynomial 61, [77, 12, 63], ⟨13, true, (61061/200000)⟩⟩, ⟨.polynomial 82, [11, 7, 56], ⟨58, true, (219499/500000)⟩⟩, ⟨.polynomial 0, [74, 72, 15], ⟨125, true, (395791/1000000)⟩⟩, ⟨.polynomial 63, [74, 7, 58], ⟨258, true, (197643/500000)⟩⟩, ⟨.polynomial 65, [74, 73, 21], ⟨127, true, (88763/250000)⟩⟩, ⟨.polynomial 70, [67, 23, 61], ⟨456, true, (309313/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (309313/1000000)⟩, ⟨127, true, (88763/250000)⟩, ⟨258, true, (197643/500000)⟩, ⟨125, true, (395791/1000000)⟩, ⟨58, true, (219499/500000)⟩, ⟨13, true, (61061/200000)⟩, ⟨27, true, (62017/200000)⟩, ⟨249, true, (723163/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [62, 61, 11], ⟨568, true, (87131/250000)⟩⟩, ⟨.polynomial 2, [6, 5, 38, 42, 58], ⟨18, true, (201659/1000000)⟩⟩, ⟨.polynomial 3, [10, 84, 7, 32, 57], ⟨15, true, (62529/500000)⟩⟩, ⟨.polynomial 4, [11, 84, 86, 7, 59], ⟨56, true, (94961/500000)⟩⟩, ⟨.polynomial 6, [12, 76, 41, 31, 62], ⟨358, true, (68677/500000)⟩⟩, ⟨.polynomial 73, [33, 45, 12, 77, 52], ⟨248, true, (9911/100000)⟩⟩, ⟨.polynomial 7, [0, 72, 13, 73, 58], ⟨489, true, (27707/250000)⟩⟩, ⟨.polynomial 8, [86, 71, 14, 72, 50], ⟨247, true, (105417/500000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (105417/500000)⟩, ⟨489, true, (27707/250000)⟩, ⟨248, true, (9911/100000)⟩, ⟨358, true, (68677/500000)⟩, ⟨56, true, (94961/500000)⟩, ⟨15, true, (62529/500000)⟩, ⟨18, true, (201659/1000000)⟩, ⟨568, true, (87131/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 9, [81, 75, 80, 40, 56], ⟨148, true, (24439/200000)⟩⟩, ⟨.polynomial 12, [17, 71, 5, 79, 29], ⟨57, true, (75039/500000)⟩⟩, ⟨.polynomial 14, [15, 41, 92, 83, 55], ⟨14, true, (20667/100000)⟩⟩, ⟨.polynomial 15, [48, 78, 15, 83, 57], ⟨48, true, (136363/1000000)⟩⟩, ⟨.polynomial 16, [41, 43, 94, 19, 66], ⟨129, true, (13789/100000)⟩⟩, ⟨.polynomial 74, [91, 50, 12, 99, 15, 96, 70], ⟨268, true, (28801/250000)⟩⟩, ⟨.polynomial 20, [45, 52, 1, 2, 21, 12, 65], ⟨89, true, (302623/1000000)⟩⟩, ⟨.polynomial 21, [93, 0, 89, 19, 50, 96, 74], ⟨569, true, (186873/1000000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (186873/1000000)⟩, ⟨89, true, (302623/1000000)⟩, ⟨268, true, (28801/250000)⟩, ⟨129, true, (13789/100000)⟩, ⟨48, true, (136363/1000000)⟩, ⟨14, true, (20667/100000)⟩, ⟨57, true, (75039/500000)⟩, ⟨148, true, (24439/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 22, [91, 1, 50, 97, 90, 28, 75], ⟨679, true, (137913/1000000)⟩⟩, ⟨.polynomial 24, [100, 19, 98, 53, 54, 95, 77], ⟨368, true, (15333/100000)⟩⟩, ⟨.polynomial 25, [83, 20, 39, 21, 9, 95, 70], ⟨178, true, (125699/1000000)⟩⟩, ⟨.polynomial 26, [84, 54, 83, 22, 50, 96, 71], ⟨179, true, (148391/1000000)⟩⟩, ⟨.polynomial 83, [42, 49, 101, 27, 8, 94, 69], ⟨46, true, (27359/250000)⟩⟩, ⟨.polynomial 29, [52, 101, 8, 38, 28, 90, 72], ⟨369, true, (6989/50000)⟩⟩, ⟨.polynomial 30, [58, 87, 92, 101, 99, 95, 66], ⟨237, true, (8689/40000)⟩⟩, ⟨.polynomial 31, [56, 88, 85, 96, 93, 48, 67], ⟨367, true, (162953/1000000)⟩⟩]
def state53 : List Endpoint := [⟨367, true, (162953/1000000)⟩, ⟨237, true, (8689/40000)⟩, ⟨369, true, (6989/50000)⟩, ⟨46, true, (27359/250000)⟩, ⟨179, true, (148391/1000000)⟩, ⟨178, true, (125699/1000000)⟩, ⟨368, true, (15333/100000)⟩, ⟨679, true, (137913/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 32, [32, 89, 21, 63, 29, 92, 50], ⟨47, true, (130967/1000000)⟩⟩, ⟨.polynomial 84, [33, 46, 20, 0, 62, 93, 78], ⟨347, true, (137871/1000000)⟩⟩, ⟨.polynomial 75, [29, 90, 27, 92, 103, 57, 76], ⟨157, true, (11509/100000)⟩⟩, ⟨.polynomial 35, [98, 108, 24, 9, 32, 26, 84], ⟨168, true, (190211/1000000)⟩⟩, ⟨.polynomial 36, [59, 14, 15, 50, 35, 0, 79], ⟨689, true, (43653/200000)⟩⟩, ⟨.polynomial 76, [113, 110, 15], ⟨28, true, (75301/250000)⟩⟩, ⟨.polynomial 38, [113, 9, 47], ⟨34, true, (377509/1000000)⟩⟩, ⟨.polynomial 40, [114, 112, 13], ⟨38, true, (33933/100000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (33933/100000)⟩, ⟨34, true, (377509/1000000)⟩, ⟨28, true, (75301/250000)⟩, ⟨689, true, (43653/200000)⟩, ⟨168, true, (190211/1000000)⟩, ⟨157, true, (11509/100000)⟩, ⟨347, true, (137871/1000000)⟩, ⟨47, true, (130967/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 41, [22, 44, 93], ⟨58, true, (439201/1000000)⟩⟩, ⟨.polynomial 42, [10, 110, 103], ⟨235, true, (16129/40000)⟩⟩, ⟨.polynomial 85, [114, 108, 12], ⟨239, true, (16289/50000)⟩⟩, ⟨.polynomial 45, [113, 109, 19], ⟨259, true, (372873/1000000)⟩⟩, ⟨.polynomial 47, [112, 22, 8], ⟨128, true, (79683/200000)⟩⟩, ⟨.polynomial 48, [112, 111, 20], ⟨279, true, (323913/1000000)⟩⟩, ⟨.polynomial 49, [24, 112, 9], ⟨289, true, (426469/1000000)⟩⟩, ⟨.polynomial 51, [109, 15, 101], ⟨356, true, (348953/1000000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (348953/1000000)⟩, ⟨289, true, (426469/1000000)⟩, ⟨279, true, (323913/1000000)⟩, ⟨128, true, (79683/200000)⟩, ⟨259, true, (372873/1000000)⟩, ⟨239, true, (16289/50000)⟩, ⟨235, true, (16129/40000)⟩, ⟨58, true, (439201/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨356, true, (348953/1000000)⟩, ⟨289, true, (426469/1000000)⟩, ⟨279, true, (323913/1000000)⟩, ⟨128, true, (79683/200000)⟩, ⟨259, true, (372873/1000000)⟩, ⟨239, true, (16289/50000)⟩, ⟨235, true, (16129/40000)⟩, ⟨58, true, (439201/1000000)⟩, ⟨38, true, (33933/100000)⟩, ⟨34, true, (377509/1000000)⟩, ⟨28, true, (75301/250000)⟩, ⟨168, true, (190211/1000000)⟩, ⟨157, true, (11509/100000)⟩, ⟨347, true, (137871/1000000)⟩, ⟨47, true, (130967/1000000)⟩, ⟨367, true, (162953/1000000)⟩, ⟨237, true, (8689/40000)⟩, ⟨369, true, (6989/50000)⟩, ⟨46, true, (27359/250000)⟩, ⟨179, true, (148391/1000000)⟩, ⟨178, true, (125699/1000000)⟩, ⟨368, true, (15333/100000)⟩, ⟨679, true, (137913/1000000)⟩, ⟨268, true, (28801/250000)⟩, ⟨129, true, (13789/100000)⟩, ⟨48, true, (136363/1000000)⟩, ⟨14, true, (20667/100000)⟩, ⟨57, true, (75039/500000)⟩, ⟨148, true, (24439/200000)⟩, ⟨247, true, (105417/500000)⟩, ⟨489, true, (27707/250000)⟩, ⟨248, true, (9911/100000)⟩, ⟨358, true, (68677/500000)⟩, ⟨56, true, (94961/500000)⟩, ⟨15, true, (62529/500000)⟩, ⟨18, true, (201659/1000000)⟩, ⟨568, true, (87131/250000)⟩, ⟨456, true, (309313/1000000)⟩, ⟨127, true, (88763/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨27, true, (62017/200000)⟩, ⟨35, true, (144787/200000)⟩, ⟨279, false, (271457/500000)⟩, ⟨37, true, (389091/1000000)⟩, ⟨17, true, (7569/50000)⟩, ⟨16, true, (23861/200000)⟩, ⟨356, false, (113259/200000)⟩, ⟨478, true, (12193/125000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 48, 49, 54, 55, 58, 60, 61, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 78, [74, 71, 12], ⟨145, true, (30109/100000)⟩⟩, ⟨.polynomial 52, [72, 71, 20], ⟨149, true, (334391/1000000)⟩⟩, ⟨.polynomial 53, [14, 69, 22], ⟨158, true, (333789/1000000)⟩⟩, ⟨.polynomial 79, [7, 69], ⟨59, true, (971/8000)⟩⟩, ⟨.polynomial 54, [44, 46], ⟨29, true, (1819/12500)⟩⟩, ⟨.polynomial 56, [11, 63], ⟨234, true, (26251/200000)⟩⟩, ⟨.polynomial 80, [43, 52], ⟨345, true, (17261/125000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (107739/125000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (107739/125000)⟩, ⟨345, true, (17261/125000)⟩, ⟨234, true, (26251/200000)⟩, ⟨29, true, (1819/12500)⟩, ⟨59, true, (971/8000)⟩, ⟨158, true, (333789/1000000)⟩, ⟨149, true, (334391/1000000)⟩, ⟨145, true, (30109/100000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 31, 94, 97, 34, 93, 36], ⟨146, true, (39693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 32, 95, 98, 23, 38, 56], ⟨467, true, (61757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 33, 96, 99, 54, 48, 30], ⟨167, true, (21193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 11, 44, 99, 36, 89, 84], ⟨468, true, (110309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 88, 39, 55, 37, 90, 85], ⟨478, true, (97613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [75, 34, 99, 101, 54, 20], ⟨56, true, (37991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 35, 100, 102, 77, 46], ⟨356, false, (566233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [77, 36, 101, 103, 49, 92, 12], ⟨156, true, (105099/500000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (105099/500000)⟩, ⟨356, false, (566233/1000000)⟩, ⟨56, true, (37991/200000)⟩, ⟨478, true, (97613/1000000)⟩, ⟨468, true, (110309/1000000)⟩, ⟨167, true, (21193/125000)⟩, ⟨467, true, (61757/500000)⟩, ⟨146, true, (39693/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [64, 5, 97, 98, 10, 95, 29], ⟨346, true, (17513/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [59, 39, 97, 98, 33, 22], ⟨236, true, (18603/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 86, 33, 94, 59, 4], ⟨57, true, (1501/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 87, 34, 95, 58, 53, 64], ⟨17, true, (151509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 32, 91, 94, 29, 61, 59], ⟨37, true, (389349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 33, 92, 95, 39, 7, 66], ⟨67, true, (12439/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [72, 34, 93, 96, 47, 29, 57], ⟨78, true, (197269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [73, 35, 94, 97, 11, 59, 34], ⟨678, true, (8147/50000)⟩⟩]
def state58 : List Endpoint := [⟨678, true, (8147/50000)⟩, ⟨78, true, (197269/1000000)⟩, ⟨67, true, (12439/100000)⟩, ⟨37, true, (389349/1000000)⟩, ⟨17, true, (151509/1000000)⟩, ⟨57, true, (1501/10000)⟩, ⟨236, true, (18603/200000)⟩, ⟨346, true, (17513/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨678, true, (8147/50000)⟩, ⟨78, true, (197269/1000000)⟩, ⟨67, true, (12439/100000)⟩, ⟨37, true, (389349/1000000)⟩, ⟨17, true, (151509/1000000)⟩, ⟨57, true, (1501/10000)⟩, ⟨236, true, (18603/200000)⟩, ⟨346, true, (17513/100000)⟩, ⟨156, true, (105099/500000)⟩, ⟨356, false, (566233/1000000)⟩, ⟨478, true, (97613/1000000)⟩, ⟨468, true, (110309/1000000)⟩, ⟨167, true, (21193/125000)⟩, ⟨467, true, (61757/500000)⟩, ⟨146, true, (39693/200000)⟩, ⟨135, false, (107739/125000)⟩, ⟨345, true, (17261/125000)⟩, ⟨234, true, (26251/200000)⟩, ⟨29, true, (1819/12500)⟩, ⟨59, true, (971/8000)⟩, ⟨149, true, (334391/1000000)⟩, ⟨145, true, (30109/100000)⟩, ⟨356, true, (348953/1000000)⟩, ⟨289, true, (426469/1000000)⟩, ⟨279, true, (323913/1000000)⟩, ⟨128, true, (79683/200000)⟩, ⟨259, true, (372873/1000000)⟩, ⟨235, true, (16129/40000)⟩, ⟨38, true, (33933/100000)⟩, ⟨28, true, (75301/250000)⟩, ⟨347, true, (137871/1000000)⟩, ⟨237, true, (8689/40000)⟩, ⟨369, true, (6989/50000)⟩, ⟨179, true, (148391/1000000)⟩, ⟨129, true, (13789/100000)⟩, ⟨489, true, (27707/250000)⟩, ⟨248, true, (9911/100000)⟩, ⟨15, true, (62529/500000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 37, 40, 41, 43, 48, 54, 55, 58, 63, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [41, 33, 62, 63, 36, 25, 23], ⟨278, true, (209671/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [42, 34, 63, 64, 49, 35], ⟨279, false, (542809/1000000)⟩⟩, ⟨.polynomial 58, [4, 62], ⟨35, true, (9053/12500)⟩⟩, ⟨.polynomial 59, [76, 16], ⟨249, true, (180841/250000)⟩⟩, ⟨.polynomial 60, [85, 6, 77], ⟨27, true, (31039/100000)⟩⟩, ⟨.polynomial 82, [10, 6, 64], ⟨58, true, (440369/1000000)⟩⟩, ⟨.polynomial 86, [12, 78, 38], ⟨239, true, (65159/200000)⟩⟩, ⟨.polynomial 0, [83, 81, 15], ⟨125, true, (198099/500000)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (198099/500000)⟩, ⟨239, true, (65159/200000)⟩, ⟨58, true, (440369/1000000)⟩, ⟨27, true, (31039/100000)⟩, ⟨249, true, (180841/250000)⟩, ⟨35, true, (9053/12500)⟩, ⟨279, false, (542809/1000000)⟩, ⟨278, true, (209671/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [83, 7, 67], ⟨258, true, (395671/1000000)⟩⟩, ⟨.polynomial 65, [83, 82, 21], ⟨127, true, (44443/125000)⟩⟩, ⟨.polynomial 70, [76, 23, 70], ⟨456, true, (154757/500000)⟩⟩, ⟨.polynomial 71, [71, 70, 11], ⟨568, true, (17447/50000)⟩⟩, ⟨.polynomial 2, [50, 6, 40, 49, 67], ⟨18, true, (6323/31250)⟩⟩, ⟨.polynomial 3, [10, 92, 51, 32, 66], ⟨15, true, (125257/1000000)⟩⟩, ⟨.polynomial 4, [11, 92, 94, 8, 68], ⟨56, true, (47549/250000)⟩⟩, ⟨.polynomial 87, [46, 87, 8, 88, 13], ⟨236, true, (23259/250000)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (23259/250000)⟩, ⟨56, true, (47549/250000)⟩, ⟨15, true, (125257/1000000)⟩, ⟨18, true, (6323/31250)⟩, ⟨568, true, (17447/50000)⟩, ⟨456, true, (154757/500000)⟩, ⟨127, true, (44443/125000)⟩, ⟨258, true, (395671/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 6, [13, 86, 44, 32, 72], ⟨358, true, (137519/1000000)⟩⟩, ⟨.polynomial 73, [34, 52, 13, 87, 62], ⟨248, true, (19829/200000)⟩⟩, ⟨.polynomial 7, [0, 82, 14, 83, 68], ⟨489, true, (110859/1000000)⟩⟩, ⟨.polynomial 8, [96, 81, 15, 82, 60], ⟨247, true, (210869/1000000)⟩⟩, ⟨.polynomial 9, [91, 85, 90, 41, 66], ⟨148, true, (24451/200000)⟩⟩, ⟨.polynomial 12, [18, 81, 6, 89, 30], ⟨57, true, (15019/100000)⟩⟩, ⟨.polynomial 14, [60, 42, 101, 93, 65], ⟨14, true, (103489/500000)⟩⟩, ⟨.polynomial 15, [51, 88, 17, 93, 67], ⟨48, true, (136641/1000000)⟩⟩]
def state61 : List Endpoint := [⟨48, true, (136641/1000000)⟩, ⟨14, true, (103489/500000)⟩, ⟨57, true, (15019/100000)⟩, ⟨148, true, (24451/200000)⟩, ⟨247, true, (210869/1000000)⟩, ⟨489, true, (110859/1000000)⟩, ⟨248, true, (19829/200000)⟩, ⟨358, true, (137519/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 16, [42, 44, 103, 20, 76], ⟨129, true, (13819/100000)⟩⟩, ⟨.polynomial 74, [101, 53, 13, 108, 16, 105, 80], ⟨268, true, (7207/62500)⟩⟩, ⟨.polynomial 20, [46, 55, 1, 2, 22, 13, 75], ⟨89, true, (303659/1000000)⟩⟩, ⟨.polynomial 21, [103, 0, 99, 21, 53, 105, 84], ⟨569, true, (18751/100000)⟩⟩, ⟨.polynomial 22, [101, 1, 52, 106, 100, 29, 85], ⟨679, true, (69239/500000)⟩⟩, ⟨.polynomial 24, [109, 20, 107, 56, 57, 105, 87], ⟨368, true, (153413/1000000)⟩⟩, ⟨.polynomial 25, [93, 21, 40, 22, 9, 105, 80], ⟨178, true, (3933/31250)⟩⟩, ⟨.polynomial 26, [94, 57, 93, 23, 51, 106, 81], ⟨179, true, (148727/1000000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (148727/1000000)⟩, ⟨178, true, (3933/31250)⟩, ⟨368, true, (153413/1000000)⟩, ⟨679, true, (69239/500000)⟩, ⟨569, true, (18751/100000)⟩, ⟨89, true, (303659/1000000)⟩, ⟨268, true, (7207/62500)⟩, ⟨129, true, (13819/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 83, [43, 50, 110, 28, 8, 104, 79], ⟨46, true, (5479/50000)⟩⟩, ⟨.polynomial 29, [53, 17, 8, 40, 29, 100, 82], ⟨369, true, (69979/500000)⟩⟩, ⟨.polynomial 30, [61, 97, 102, 111, 109, 105, 76], ⟨237, true, (217227/1000000)⟩⟩, ⟨.polynomial 31, [57, 98, 95, 106, 103, 49, 77], ⟨367, true, (163017/1000000)⟩⟩, ⟨.polynomial 32, [33, 99, 22, 66, 74, 102, 51], ⟨47, true, (131123/1000000)⟩⟩, ⟨.polynomial 84, [34, 47, 20, 0, 65, 103, 88], ⟨347, true, (27607/200000)⟩⟩, ⟨.polynomial 75, [30, 100, 28, 102, 113, 58, 86], ⟨157, true, (5763/50000)⟩⟩, ⟨.polynomial 35, [108, 117, 25, 9, 77, 27, 94], ⟨168, true, (190403/1000000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (190403/1000000)⟩, ⟨157, true, (5763/50000)⟩, ⟨347, true, (27607/200000)⟩, ⟨47, true, (131123/1000000)⟩, ⟨367, true, (163017/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨369, true, (69979/500000)⟩, ⟨46, true, (5479/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨168, true, (190403/1000000)⟩, ⟨157, true, (5763/50000)⟩, ⟨347, true, (27607/200000)⟩, ⟨47, true, (131123/1000000)⟩, ⟨367, true, (163017/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨369, true, (69979/500000)⟩, ⟨46, true, (5479/50000)⟩, ⟨179, true, (148727/1000000)⟩, ⟨178, true, (3933/31250)⟩, ⟨368, true, (153413/1000000)⟩, ⟨679, true, (69239/500000)⟩, ⟨569, true, (18751/100000)⟩, ⟨268, true, (7207/62500)⟩, ⟨129, true, (13819/100000)⟩, ⟨48, true, (136641/1000000)⟩, ⟨14, true, (103489/500000)⟩, ⟨57, true, (15019/100000)⟩, ⟨148, true, (24451/200000)⟩, ⟨247, true, (210869/1000000)⟩, ⟨489, true, (110859/1000000)⟩, ⟨248, true, (19829/200000)⟩, ⟨358, true, (137519/1000000)⟩, ⟨236, true, (23259/250000)⟩, ⟨56, true, (47549/250000)⟩, ⟨15, true, (125257/1000000)⟩, ⟨18, true, (6323/31250)⟩, ⟨568, true, (17447/50000)⟩, ⟨456, true, (154757/500000)⟩, ⟨127, true, (44443/125000)⟩, ⟨27, true, (31039/100000)⟩, ⟨249, true, (180841/250000)⟩, ⟨35, true, (9053/12500)⟩, ⟨279, false, (542809/1000000)⟩, ⟨78, true, (197269/1000000)⟩, ⟨37, true, (389349/1000000)⟩, ⟨17, true, (151509/1000000)⟩, ⟨346, true, (17513/100000)⟩, ⟨356, false, (566233/1000000)⟩, ⟨478, true, (97613/1000000)⟩, ⟨468, true, (110309/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨149, true, (334391/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 37, 38, 41, 43, 44, 47, 49, 50, 51, 57, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 36, [42, 13, 14, 40, 31, 0, 54], ⟨689, true, (218679/1000000)⟩⟩, ⟨.polynomial 76, [87, 84, 14], ⟨28, true, (4708/15625)⟩⟩, ⟨.polynomial 38, [87, 9, 39], ⟨34, true, (37771/100000)⟩⟩, ⟨.polynomial 40, [88, 86, 13], ⟨38, true, (339413/1000000)⟩⟩, ⟨.polynomial 41, [21, 38, 68], ⟨58, true, (440459/1000000)⟩⟩, ⟨.polynomial 42, [10, 85, 78], ⟨235, true, (403227/1000000)⟩⟩, ⟨.polynomial 85, [29, 83, 12], ⟨239, true, (162997/500000)⟩⟩, ⟨.polynomial 45, [88, 84, 19], ⟨259, true, (37351/100000)⟩⟩]
def state64 : List Endpoint := [⟨259, true, (37351/100000)⟩, ⟨239, true, (162997/500000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨58, true, (440459/1000000)⟩, ⟨38, true, (339413/1000000)⟩, ⟨34, true, (37771/100000)⟩, ⟨28, true, (4708/15625)⟩, ⟨689, true, (218679/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [87, 21, 8], ⟨128, true, (79743/200000)⟩⟩, ⟨.polynomial 48, [87, 86, 20], ⟨279, true, (162239/500000)⟩⟩, ⟨.polynomial 49, [23, 87, 9], ⟨289, true, (426991/1000000)⟩⟩, ⟨.polynomial 51, [84, 15, 76], ⟨356, true, (349017/1000000)⟩⟩, ⟨.polynomial 78, [83, 80, 13], ⟨145, true, (15063/50000)⟩⟩, ⟨.polynomial 52, [81, 80, 21], ⟨149, true, (334727/1000000)⟩⟩, ⟨.polynomial 53, [15, 78, 23], ⟨158, true, (83529/250000)⟩⟩, ⟨.polynomial 79, [7, 78], ⟨59, true, (60791/500000)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (60791/500000)⟩, ⟨158, true, (83529/250000)⟩, ⟨149, true, (334727/1000000)⟩, ⟨145, true, (15063/50000)⟩, ⟨356, true, (349017/1000000)⟩, ⟨289, true, (426991/1000000)⟩, ⟨279, true, (162239/500000)⟩, ⟨128, true, (79743/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [46, 49], ⟨29, true, (29139/200000)⟩⟩, ⟨.polynomial 80, [45, 55], ⟨345, true, (138197/1000000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (861803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 32, 102, 105, 35, 101, 37], ⟨146, true, (198583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 33, 103, 106, 23, 39, 59], ⟨467, true, (61801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 34, 104, 107, 57, 50, 30], ⟨167, true, (169757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 10, 46, 107, 37, 97, 92], ⟨468, true, (110423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 96, 40, 58, 38, 98, 93], ⟨478, true, (48821/500000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (48821/500000)⟩, ⟨468, true, (110423/1000000)⟩, ⟨167, true, (169757/1000000)⟩, ⟨467, true, (61801/500000)⟩, ⟨146, true, (198583/1000000)⟩, ⟨135, false, (861803/1000000)⟩, ⟨345, true, (138197/1000000)⟩, ⟨29, true, (29139/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 34, 107, 109, 56, 19], ⟨56, true, (190211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 35, 108, 110, 85, 47], ⟨356, false, (283103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [85, 36, 109, 111, 51, 100, 11], ⟨156, true, (42077/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [72, 5, 105, 106, 68, 103, 29], ⟨346, true, (175153/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [61, 39, 105, 106, 33, 21], ⟨236, true, (9307/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 94, 33, 102, 61, 4], ⟨57, true, (150199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 95, 34, 103, 73, 55, 74], ⟨17, true, (151569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [78, 32, 99, 102, 28, 63, 74], ⟨37, true, (389463/1000000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (389463/1000000)⟩, ⟨17, true, (151569/1000000)⟩, ⟨57, true, (150199/1000000)⟩, ⟨236, true, (9307/100000)⟩, ⟨346, true, (175153/1000000)⟩, ⟨156, true, (42077/200000)⟩, ⟨356, false, (283103/500000)⟩, ⟨56, true, (190211/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨37, true, (389463/1000000)⟩, ⟨17, true, (151569/1000000)⟩, ⟨57, true, (150199/1000000)⟩, ⟨236, true, (9307/100000)⟩, ⟨346, true, (175153/1000000)⟩, ⟨156, true, (42077/200000)⟩, ⟨356, false, (283103/500000)⟩, ⟨56, true, (190211/1000000)⟩, ⟨478, true, (48821/500000)⟩, ⟨468, true, (110423/1000000)⟩, ⟨167, true, (169757/1000000)⟩, ⟨467, true, (61801/500000)⟩, ⟨146, true, (198583/1000000)⟩, ⟨135, false, (861803/1000000)⟩, ⟨345, true, (138197/1000000)⟩, ⟨29, true, (29139/200000)⟩, ⟨59, true, (60791/500000)⟩, ⟨149, true, (334727/1000000)⟩, ⟨145, true, (15063/50000)⟩, ⟨356, true, (349017/1000000)⟩, ⟨289, true, (426991/1000000)⟩, ⟨279, true, (162239/500000)⟩, ⟨128, true, (79743/200000)⟩, ⟨259, true, (37351/100000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨58, true, (440459/1000000)⟩, ⟨38, true, (339413/1000000)⟩, ⟨28, true, (4708/15625)⟩, ⟨168, true, (190403/1000000)⟩, ⟨157, true, (5763/50000)⟩, ⟨347, true, (27607/200000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨369, true, (69979/500000)⟩, ⟨46, true, (5479/50000)⟩, ⟨179, true, (148727/1000000)⟩, ⟨129, true, (13819/100000)⟩, ⟨48, true, (136641/1000000)⟩, ⟨489, true, (110859/1000000)⟩, ⟨248, true, (19829/200000)⟩, ⟨15, true, (125257/1000000)⟩, ⟨18, true, (6323/31250)⟩, ⟨568, true, (17447/50000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 37, 38, 39, 40, 46, 47, 52, 53, 57, 58, 59, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 29, 68, 71, 33, 7, 44], ⟨67, true, (124529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 30, 69, 72, 37, 26, 41], ⟨78, true, (12361/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [49, 31, 70, 73, 11, 43, 30], ⟨678, true, (163117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [49, 37, 70, 71, 41, 25, 23], ⟨278, true, (104919/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [50, 38, 71, 72, 57, 39], ⟨279, false, (135689/250000)⟩⟩, ⟨.polynomial 58, [4, 70], ⟨35, true, (724379/1000000)⟩⟩, ⟨.polynomial 59, [84, 17], ⟨249, true, (180863/250000)⟩⟩, ⟨.polynomial 60, [93, 6, 85], ⟨27, true, (310529/1000000)⟩⟩]
def state68 : List Endpoint := [⟨27, true, (310529/1000000)⟩, ⟨249, true, (180863/250000)⟩, ⟨35, true, (724379/1000000)⟩, ⟨279, false, (135689/250000)⟩, ⟨278, true, (104919/500000)⟩, ⟨678, true, (163117/1000000)⟩, ⟨78, true, (12361/62500)⟩, ⟨67, true, (124529/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 82, [10, 6, 72], ⟨58, true, (17639/40000)⟩⟩, ⟨.polynomial 86, [12, 86, 41], ⟨239, true, (81507/250000)⟩⟩, ⟨.polynomial 0, [91, 89, 15], ⟨125, true, (79277/200000)⟩⟩, ⟨.polynomial 63, [91, 7, 75], ⟨258, true, (197919/500000)⟩⟩, ⟨.polynomial 65, [91, 90, 22], ⟨127, true, (355757/1000000)⟩⟩, ⟨.polynomial 70, [84, 24, 78], ⟨456, true, (154801/500000)⟩⟩, ⟨.polynomial 71, [79, 78, 11], ⟨568, true, (349117/1000000)⟩⟩, ⟨.polynomial 2, [58, 6, 41, 54, 75], ⟨18, true, (50659/250000)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (50659/250000)⟩, ⟨568, true, (349117/1000000)⟩, ⟨456, true, (154801/500000)⟩, ⟨127, true, (355757/1000000)⟩, ⟨258, true, (197919/500000)⟩, ⟨125, true, (79277/200000)⟩, ⟨239, true, (81507/250000)⟩, ⟨58, true, (17639/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 3, [10, 100, 59, 32, 74], ⟨15, true, (125349/1000000)⟩⟩, ⟨.polynomial 4, [11, 100, 102, 8, 76], ⟨56, true, (95159/500000)⟩⟩, ⟨.polynomial 87, [49, 95, 8, 96, 13], ⟨236, true, (18617/200000)⟩⟩, ⟨.polynomial 6, [13, 94, 45, 33, 80], ⟨358, true, (137593/1000000)⟩⟩, ⟨.polynomial 73, [62, 57, 13, 95, 70], ⟨248, true, (2479/25000)⟩⟩, ⟨.polynomial 7, [0, 90, 14, 91, 76], ⟨489, true, (110873/1000000)⟩⟩, ⟨.polynomial 8, [104, 89, 15, 90, 68], ⟨247, true, (42177/200000)⟩⟩, ⟨.polynomial 9, [99, 93, 98, 41, 74], ⟨148, true, (122283/1000000)⟩⟩]
def state70 : List Endpoint := [⟨148, true, (122283/1000000)⟩, ⟨247, true, (42177/200000)⟩, ⟨489, true, (110873/1000000)⟩, ⟨248, true, (2479/25000)⟩, ⟨358, true, (137593/1000000)⟩, ⟨236, true, (18617/200000)⟩, ⟨56, true, (95159/500000)⟩, ⟨15, true, (125349/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 12, [18, 89, 6, 97, 30], ⟨57, true, (939/6250)⟩⟩, ⟨.polynomial 14, [68, 42, 109, 101, 73], ⟨14, true, (103563/500000)⟩⟩, ⟨.polynomial 15, [52, 96, 17, 101, 75], ⟨48, true, (68381/500000)⟩⟩, ⟨.polynomial 16, [42, 44, 111, 20, 84], ⟨129, true, (17291/125000)⟩⟩, ⟨.polynomial 74, [109, 54, 13, 116, 16, 113, 88], ⟨268, true, (115357/1000000)⟩⟩, ⟨.polynomial 20, [46, 56, 1, 2, 22, 13, 83], ⟨89, true, (2433/8000)⟩⟩, ⟨.polynomial 21, [111, 0, 107, 21, 53, 113, 92], ⟨569, true, (187797/1000000)⟩⟩, ⟨.polynomial 22, [109, 1, 52, 114, 108, 29, 93], ⟨679, true, (8671/62500)⟩⟩]
def state71 : List Endpoint := [⟨679, true, (8671/62500)⟩, ⟨569, true, (187797/1000000)⟩, ⟨89, true, (2433/8000)⟩, ⟨268, true, (115357/1000000)⟩, ⟨129, true, (17291/125000)⟩, ⟨48, true, (68381/500000)⟩, ⟨14, true, (103563/500000)⟩, ⟨57, true, (939/6250)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨679, true, (8671/62500)⟩, ⟨569, true, (187797/1000000)⟩, ⟨268, true, (115357/1000000)⟩, ⟨129, true, (17291/125000)⟩, ⟨48, true, (68381/500000)⟩, ⟨14, true, (103563/500000)⟩, ⟨57, true, (939/6250)⟩, ⟨148, true, (122283/1000000)⟩, ⟨247, true, (42177/200000)⟩, ⟨489, true, (110873/1000000)⟩, ⟨248, true, (2479/25000)⟩, ⟨358, true, (137593/1000000)⟩, ⟨236, true, (18617/200000)⟩, ⟨56, true, (95159/500000)⟩, ⟨15, true, (125349/1000000)⟩, ⟨18, true, (50659/250000)⟩, ⟨568, true, (349117/1000000)⟩, ⟨456, true, (154801/500000)⟩, ⟨127, true, (355757/1000000)⟩, ⟨258, true, (197919/500000)⟩, ⟨125, true, (79277/200000)⟩, ⟨27, true, (310529/1000000)⟩, ⟨249, true, (180863/250000)⟩, ⟨35, true, (724379/1000000)⟩, ⟨279, false, (135689/250000)⟩, ⟨78, true, (12361/62500)⟩, ⟨37, true, (389463/1000000)⟩, ⟨17, true, (151569/1000000)⟩, ⟨346, true, (175153/1000000)⟩, ⟨356, false, (283103/500000)⟩, ⟨478, true, (48821/500000)⟩, ⟨468, true, (110423/1000000)⟩, ⟨146, true, (198583/1000000)⟩, ⟨135, false, (861803/1000000)⟩, ⟨29, true, (29139/200000)⟩, ⟨149, true, (334727/1000000)⟩, ⟨356, true, (349017/1000000)⟩, ⟨259, true, (37351/100000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨38, true, (339413/1000000)⟩, ⟨347, true, (27607/200000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 32, 33, 36, 38, 40, 41, 44, 45, 47, 49, 51, 55, 56, 58, 62, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 24, [85, 19, 83, 38, 39, 81, 63], ⟨368, true, (153447/1000000)⟩⟩, ⟨.polynomial 25, [69, 20, 31, 21, 8, 81, 56], ⟨178, true, (62963/500000)⟩⟩, ⟨.polynomial 26, [70, 39, 69, 22, 37, 82, 57], ⟨179, true, (148883/1000000)⟩⟩, ⟨.polynomial 83, [34, 37, 86, 25, 7, 80, 55], ⟨46, true, (109643/1000000)⟩⟩, ⟨.polynomial 29, [39, 16, 7, 32, 26, 76, 58], ⟨369, true, (140053/1000000)⟩⟩, ⟨.polynomial 31, [41, 73, 70, 81, 78, 37, 52], ⟨367, true, (163047/1000000)⟩⟩, ⟨.polynomial 32, [29, 74, 20, 46, 49, 77, 39], ⟨47, true, (131193/1000000)⟩⟩, ⟨.polynomial 84, [30, 37, 18, 0, 46, 78, 63], ⟨347, true, (27621/200000)⟩⟩]
def state72 : List Endpoint := [⟨347, true, (27621/200000)⟩, ⟨47, true, (131193/1000000)⟩, ⟨367, true, (163047/1000000)⟩, ⟨369, true, (140053/1000000)⟩, ⟨46, true, (109643/1000000)⟩, ⟨179, true, (148883/1000000)⟩, ⟨178, true, (62963/500000)⟩, ⟨368, true, (153447/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [28, 75, 26, 77, 88, 43, 61], ⟨157, true, (57669/500000)⟩⟩, ⟨.polynomial 35, [83, 92, 23, 8, 52, 25, 69], ⟨168, true, (95243/500000)⟩⟩, ⟨.polynomial 36, [45, 12, 13, 41, 32, 0, 64], ⟨689, true, (218863/1000000)⟩⟩, ⟨.polynomial 76, [97, 94, 13], ⟨28, true, (301357/1000000)⟩⟩, ⟨.polynomial 40, [97, 95, 11], ⟨38, true, (339447/1000000)⟩⟩, ⟨.polynomial 41, [19, 38, 77], ⟨58, true, (55127/125000)⟩⟩, ⟨.polynomial 85, [26, 91, 9], ⟨239, true, (163069/500000)⟩⟩, ⟨.polynomial 45, [96, 92, 16], ⟨259, true, (373797/1000000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (373797/1000000)⟩, ⟨239, true, (163069/500000)⟩, ⟨58, true, (55127/125000)⟩, ⟨38, true, (339447/1000000)⟩, ⟨28, true, (301357/1000000)⟩, ⟨689, true, (218863/1000000)⟩, ⟨168, true, (95243/500000)⟩, ⟨157, true, (57669/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 47, [95, 18, 6], ⟨128, true, (398843/1000000)⟩⟩, ⟨.polynomial 48, [95, 94, 17], ⟨279, true, (5074/15625)⟩⟩, ⟨.polynomial 49, [20, 95, 7], ⟨289, true, (21361/50000)⟩⟩, ⟨.polynomial 51, [92, 13, 84], ⟨356, true, (349047/1000000)⟩⟩, ⟨.polynomial 78, [91, 88, 11], ⟨145, true, (150669/500000)⟩⟩, ⟨.polynomial 52, [89, 88, 18], ⟨149, true, (334883/1000000)⟩⟩, ⟨.polynomial 53, [13, 86, 20], ⟨158, true, (41783/125000)⟩⟩, ⟨.polynomial 79, [7, 86], ⟨59, true, (4867/40000)⟩⟩]
def state74 : List Endpoint := [⟨59, true, (4867/40000)⟩, ⟨158, true, (41783/125000)⟩, ⟨149, true, (334883/1000000)⟩, ⟨145, true, (150669/500000)⟩, ⟨356, true, (349047/1000000)⟩, ⟨289, true, (21361/50000)⟩, ⟨279, true, (5074/15625)⟩, ⟨128, true, (398843/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 54, [45, 48], ⟨29, true, (9111/62500)⟩⟩, ⟨.polynomial 80, [42, 54], ⟨345, true, (34561/250000)⟩⟩, ⟨.polynomial 81, [0], ⟨135, false, (215439/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 29, 110, 113, 32, 109, 34], ⟨146, true, (99319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 30, 111, 114, 21, 36, 58], ⟨467, true, (3091/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 31, 112, 115, 56, 47, 27], ⟨167, true, (169851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [90, 10, 43, 115, 34, 105, 100], ⟨468, true, (110473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [91, 104, 37, 57, 35, 106, 101], ⟨478, true, (19531/200000)⟩⟩]
def state75 : List Endpoint := [⟨478, true, (19531/200000)⟩, ⟨468, true, (110473/1000000)⟩, ⟨167, true, (169851/1000000)⟩, ⟨467, true, (3091/25000)⟩, ⟨146, true, (99319/500000)⟩, ⟨135, false, (215439/250000)⟩, ⟨345, true, (34561/250000)⟩, ⟨29, true, (9111/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨478, true, (19531/200000)⟩, ⟨468, true, (110473/1000000)⟩, ⟨167, true, (169851/1000000)⟩, ⟨467, true, (3091/25000)⟩, ⟨146, true, (99319/500000)⟩, ⟨135, false, (215439/250000)⟩, ⟨345, true, (34561/250000)⟩, ⟨29, true, (9111/62500)⟩, ⟨59, true, (4867/40000)⟩, ⟨158, true, (41783/125000)⟩, ⟨149, true, (334883/1000000)⟩, ⟨145, true, (150669/500000)⟩, ⟨356, true, (349047/1000000)⟩, ⟨289, true, (21361/50000)⟩, ⟨279, true, (5074/15625)⟩, ⟨128, true, (398843/1000000)⟩, ⟨259, true, (373797/1000000)⟩, ⟨239, true, (163069/500000)⟩, ⟨58, true, (55127/125000)⟩, ⟨38, true, (339447/1000000)⟩, ⟨28, true, (301357/1000000)⟩, ⟨168, true, (95243/500000)⟩, ⟨157, true, (57669/500000)⟩, ⟨347, true, (27621/200000)⟩, ⟨367, true, (163047/1000000)⟩, ⟨369, true, (140053/1000000)⟩, ⟨46, true, (109643/1000000)⟩, ⟨179, true, (148883/1000000)⟩, ⟨368, true, (153447/1000000)⟩, ⟨679, true, (8671/62500)⟩, ⟨129, true, (17291/125000)⟩, ⟨48, true, (68381/500000)⟩, ⟨489, true, (110873/1000000)⟩, ⟨248, true, (2479/25000)⟩, ⟨358, true, (137593/1000000)⟩, ⟨15, true, (125349/1000000)⟩, ⟨18, true, (50659/250000)⟩, ⟨568, true, (349117/1000000)⟩, ⟨35, true, (724379/1000000)⟩, ⟨279, false, (135689/250000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 31, 32, 35, 36, 41, 42, 43, 46, 47, 48, 55, 56, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [59, 28, 83, 85, 38, 18], ⟨56, true, (47581/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [60, 29, 84, 86, 61, 35], ⟨356, false, (283097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 30, 85, 87, 37, 76, 11], ⟨156, true, (210471/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [48, 5, 81, 82, 45, 79, 26], ⟨346, true, (175163/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [43, 33, 81, 82, 45, 21], ⟨236, true, (5819/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 70, 29, 78, 43, 4], ⟨57, true, (37561/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 71, 30, 79, 49, 41, 50], ⟨17, true, (37899/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 29, 75, 78, 33, 6, 51], ⟨67, true, (12459/100000)⟩⟩]
def state76 : List Endpoint := [⟨67, true, (12459/100000)⟩, ⟨17, true, (37899/250000)⟩, ⟨57, true, (37561/250000)⟩, ⟨236, true, (5819/62500)⟩, ⟨346, true, (175163/1000000)⟩, ⟨156, true, (210471/1000000)⟩, ⟨356, false, (283097/500000)⟩, ⟨56, true, (47581/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 30, 76, 79, 39, 26, 44], ⟨78, true, (98999/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 31, 77, 80, 10, 46, 30], ⟨678, true, (81597/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [56, 37, 77, 78, 43, 25, 23], ⟨278, true, (209911/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [57, 38, 78, 79, 64, 41], ⟨279, false, (135683/250000)⟩⟩, ⟨.polynomial 58, [4, 77], ⟨35, true, (18111/25000)⟩⟩, ⟨.polynomial 59, [91, 16], ⟨249, true, (72349/100000)⟩⟩, ⟨.polynomial 60, [100, 6, 92], ⟨27, true, (31059/100000)⟩⟩, ⟨.polynomial 82, [9, 6, 79], ⟨58, true, (220621/500000)⟩⟩]
def state77 : List Endpoint := [⟨58, true, (220621/500000)⟩, ⟨27, true, (31059/100000)⟩, ⟨249, true, (72349/100000)⟩, ⟨35, true, (18111/25000)⟩, ⟨279, false, (135683/250000)⟩, ⟨278, true, (209911/1000000)⟩, ⟨678, true, (81597/500000)⟩, ⟨78, true, (98999/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 86, [11, 93, 41], ⟨239, true, (326157/1000000)⟩⟩, ⟨.polynomial 0, [98, 96, 14], ⟨125, true, (396471/1000000)⟩⟩, ⟨.polynomial 63, [98, 7, 82], ⟨258, true, (395911/1000000)⟩⟩, ⟨.polynomial 65, [98, 97, 21], ⟨127, true, (355851/1000000)⟩⟩, ⟨.polynomial 71, [85, 84, 10], ⟨568, true, (174597/500000)⟩⟩, ⟨.polynomial 2, [64, 5, 40, 56, 81], ⟨18, true, (20277/100000)⟩⟩, ⟨.polynomial 3, [9, 106, 65, 30, 80], ⟨15, true, (12539/100000)⟩⟩, ⟨.polynomial 4, [10, 106, 108, 7, 82], ⟨56, true, (190371/1000000)⟩⟩]
def state78 : List Endpoint := [⟨56, true, (190371/1000000)⟩, ⟨15, true, (12539/100000)⟩, ⟨18, true, (20277/100000)⟩, ⟨568, true, (174597/500000)⟩, ⟨127, true, (355851/1000000)⟩, ⟨258, true, (395911/1000000)⟩, ⟨125, true, (396471/1000000)⟩, ⟨239, true, (326157/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨56, true, (190371/1000000)⟩, ⟨15, true, (12539/100000)⟩, ⟨18, true, (20277/100000)⟩, ⟨568, true, (174597/500000)⟩, ⟨127, true, (355851/1000000)⟩, ⟨258, true, (395911/1000000)⟩, ⟨125, true, (396471/1000000)⟩, ⟨239, true, (326157/1000000)⟩, ⟨58, true, (220621/500000)⟩, ⟨27, true, (31059/100000)⟩, ⟨249, true, (72349/100000)⟩, ⟨35, true, (18111/25000)⟩, ⟨279, false, (135683/250000)⟩, ⟨78, true, (98999/500000)⟩, ⟨17, true, (37899/250000)⟩, ⟨346, true, (175163/1000000)⟩, ⟨356, false, (283097/500000)⟩, ⟨478, true, (19531/200000)⟩, ⟨468, true, (110473/1000000)⟩, ⟨146, true, (99319/500000)⟩, ⟨135, false, (215439/250000)⟩, ⟨345, true, (34561/250000)⟩, ⟨29, true, (9111/62500)⟩, ⟨149, true, (334883/1000000)⟩, ⟨145, true, (150669/500000)⟩, ⟨356, true, (349047/1000000)⟩, ⟨279, true, (5074/15625)⟩, ⟨259, true, (373797/1000000)⟩, ⟨38, true, (339447/1000000)⟩, ⟨28, true, (301357/1000000)⟩, ⟨347, true, (27621/200000)⟩, ⟨489, true, (110873/1000000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 22, 24, 25, 28, 29, 30, 31, 34, 35, 36, 38, 40, 43, 44, 47, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [33, 68, 7, 69, 12], ⟨236, true, (93111/1000000)⟩⟩, ⟨.polynomial 6, [12, 67, 29, 22, 53], ⟨358, true, (1101/8000)⟩⟩, ⟨.polynomial 73, [36, 33, 12, 68, 44], ⟨248, true, (49583/500000)⟩⟩, ⟨.polynomial 8, [76, 61, 13, 62, 41], ⟨247, true, (210891/1000000)⟩⟩, ⟨.polynomial 9, [71, 65, 70, 28, 47], ⟨148, true, (15287/125000)⟩⟩, ⟨.polynomial 12, [16, 61, 5, 69, 21], ⟨57, true, (150261/1000000)⟩⟩, ⟨.polynomial 14, [41, 29, 81, 73, 46], ⟨14, true, (41439/200000)⟩⟩, ⟨.polynomial 15, [35, 68, 15, 73, 48], ⟨48, true, (68407/500000)⟩⟩]
def state79 : List Endpoint := [⟨48, true, (68407/500000)⟩, ⟨14, true, (41439/200000)⟩, ⟨57, true, (150261/1000000)⟩, ⟨148, true, (15287/125000)⟩, ⟨247, true, (210891/1000000)⟩, ⟨248, true, (49583/500000)⟩, ⟨358, true, (1101/8000)⟩, ⟨236, true, (93111/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 16, [30, 31, 83, 18, 57], ⟨129, true, (138391/1000000)⟩⟩, ⟨.polynomial 74, [81, 37, 12, 88, 14, 85, 60], ⟨268, true, (115377/1000000)⟩⟩, ⟨.polynomial 20, [33, 39, 1, 2, 20, 12, 56], ⟨89, true, (304333/1000000)⟩⟩, ⟨.polynomial 21, [83, 0, 79, 19, 38, 85, 64], ⟨569, true, (7517/40000)⟩⟩, ⟨.polynomial 22, [81, 1, 38, 86, 80, 25, 65], ⟨679, true, (138851/1000000)⟩⟩, ⟨.polynomial 24, [89, 18, 87, 45, 41, 85, 67], ⟨368, true, (153461/1000000)⟩⟩, ⟨.polynomial 25, [73, 19, 31, 20, 9, 85, 61], ⟨178, true, (125957/1000000)⟩⟩, ⟨.polynomial 26, [74, 42, 73, 21, 38, 86, 62], ⟨179, true, (29791/200000)⟩⟩]
def state80 : List Endpoint := [⟨179, true, (29791/200000)⟩, ⟨178, true, (125957/1000000)⟩, ⟨368, true, (153461/1000000)⟩, ⟨679, true, (138851/1000000)⟩, ⟨569, true, (7517/40000)⟩, ⟨89, true, (304333/1000000)⟩, ⟨268, true, (115377/1000000)⟩, ⟨129, true, (138391/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 83, [34, 38, 90, 26, 8, 84, 60], ⟨46, true, (109671/1000000)⟩⟩, ⟨.polynomial 29, [40, 16, 8, 32, 27, 80, 63], ⟨369, true, (140097/1000000)⟩⟩, ⟨.polynomial 31, [43, 77, 74, 85, 82, 37, 57], ⟨367, true, (163061/1000000)⟩⟩, ⟨.polynomial 32, [30, 78, 20, 49, 54, 81, 39], ⟨47, true, (16403/125000)⟩⟩, ⟨.polynomial 84, [31, 37, 18, 0, 48, 82, 68], ⟨347, true, (17267/125000)⟩⟩, ⟨.polynomial 75, [27, 79, 25, 81, 92, 44, 66], ⟨157, true, (115373/1000000)⟩⟩, ⟨.polynomial 35, [87, 96, 23, 8, 57, 25, 73], ⟨168, true, (95261/500000)⟩⟩, ⟨.polynomial 36, [46, 13, 14, 41, 33, 0, 69], ⟨689, true, (43789/200000)⟩⟩]
def state81 : List Endpoint := [⟨689, true, (43789/200000)⟩, ⟨168, true, (95261/500000)⟩, ⟨157, true, (115373/1000000)⟩, ⟨347, true, (17267/125000)⟩, ⟨47, true, (16403/125000)⟩, ⟨367, true, (163061/1000000)⟩, ⟨369, true, (140097/1000000)⟩, ⟨46, true, (109671/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 76, [101, 98, 14], ⟨28, true, (301377/1000000)⟩⟩, ⟨.polynomial 40, [101, 99, 11], ⟨38, true, (339461/1000000)⟩⟩, ⟨.polynomial 41, [20, 39, 81], ⟨58, true, (441259/1000000)⟩⟩, ⟨.polynomial 85, [26, 95, 9], ⟨239, true, (5097/15625)⟩⟩, ⟨.polynomial 45, [100, 96, 16], ⟨259, true, (14957/40000)⟩⟩, ⟨.polynomial 47, [99, 19, 6], ⟨128, true, (398899/1000000)⟩⟩, ⟨.polynomial 48, [99, 98, 17], ⟨279, true, (324851/1000000)⟩⟩, ⟨.polynomial 49, [21, 99, 7], ⟨289, true, (213661/500000)⟩⟩]
def state82 : List Endpoint := [⟨289, true, (213661/500000)⟩, ⟨279, true, (324851/1000000)⟩, ⟨128, true, (398899/1000000)⟩, ⟨259, true, (14957/40000)⟩, ⟨239, true, (5097/15625)⟩, ⟨58, true, (441259/1000000)⟩, ⟨38, true, (339461/1000000)⟩, ⟨28, true, (301377/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨289, true, (213661/500000)⟩, ⟨279, true, (324851/1000000)⟩, ⟨128, true, (398899/1000000)⟩, ⟨259, true, (14957/40000)⟩, ⟨239, true, (5097/15625)⟩, ⟨58, true, (441259/1000000)⟩, ⟨38, true, (339461/1000000)⟩, ⟨28, true, (301377/1000000)⟩, ⟨157, true, (115373/1000000)⟩, ⟨347, true, (17267/125000)⟩, ⟨47, true, (16403/125000)⟩, ⟨367, true, (163061/1000000)⟩, ⟨369, true, (140097/1000000)⟩, ⟨46, true, (109671/1000000)⟩, ⟨179, true, (29791/200000)⟩, ⟨178, true, (125957/1000000)⟩, ⟨368, true, (153461/1000000)⟩, ⟨679, true, (138851/1000000)⟩, ⟨268, true, (115377/1000000)⟩, ⟨129, true, (138391/1000000)⟩, ⟨48, true, (68407/500000)⟩, ⟨14, true, (41439/200000)⟩, ⟨148, true, (15287/125000)⟩, ⟨247, true, (210891/1000000)⟩, ⟨248, true, (49583/500000)⟩, ⟨358, true, (1101/8000)⟩, ⟨15, true, (12539/100000)⟩, ⟨18, true, (20277/100000)⟩, ⟨127, true, (355851/1000000)⟩, ⟨27, true, (31059/100000)⟩, ⟨35, true, (18111/25000)⟩, ⟨279, false, (135683/250000)⟩, ⟨17, true, (37899/250000)⟩, ⟨478, true, (19531/200000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨127, false, (663971/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 33, 34, 36, 41, 43, 44, 46, 49, 64, 65, 66, 67, 68, 69, 70, 71, 73, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 51, [60, 11, 52], ⟨356, true, (349061/1000000)⟩⟩, ⟨.polynomial 52, [56, 55, 15], ⟨149, true, (66991/200000)⟩⟩, ⟨.polynomial 53, [10, 53, 17], ⟨158, true, (33433/100000)⟩⟩, ⟨.polynomial 54, [32, 34], ⟨29, true, (36453/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [53, 22, 74, 77, 25, 73, 26], ⟨146, true, (198663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 23, 75, 78, 15, 28, 38], ⟨467, true, (123657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [55, 24, 76, 79, 38, 34, 21], ⟨167, true, (42473/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [54, 23, 77, 79, 37, 12], ⟨56, true, (95187/500000)⟩⟩]
def state83 : List Endpoint := [⟨56, true, (95187/500000)⟩, ⟨167, true, (42473/250000)⟩, ⟨467, true, (123657/1000000)⟩, ⟨146, true, (198663/1000000)⟩, ⟨29, true, (36453/250000)⟩, ⟨158, true, (33433/100000)⟩, ⟨149, true, (66991/200000)⟩, ⟨356, true, (349061/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [55, 24, 78, 80, 56, 33], ⟨356, false, (566189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 25, 79, 81, 35, 70, 6], ⟨156, true, (21051/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [49, 3, 75, 76, 46, 73, 19], ⟨346, true, (175167/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [42, 28, 75, 76, 46, 15], ⟨236, true, (291/3125)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 64, 23, 72, 42, 4], ⟨57, true, (150263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 21, 68, 71, 26, 5, 51], ⟨67, true, (124617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 22, 69, 72, 34, 19, 41], ⟨78, true, (12381/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [55, 29, 69, 70, 39, 17, 15], ⟨278, true, (209943/1000000)⟩⟩]
def state84 : List Endpoint := [⟨278, true, (209943/1000000)⟩, ⟨78, true, (12381/62500)⟩, ⟨67, true, (124617/1000000)⟩, ⟨57, true, (150263/1000000)⟩, ⟨236, true, (291/3125)⟩, ⟨346, true, (175167/1000000)⟩, ⟨156, true, (21051/100000)⟩, ⟨356, false, (566189/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨278, true, (209943/1000000)⟩, ⟨78, true, (12381/62500)⟩, ⟨67, true, (124617/1000000)⟩, ⟨57, true, (150263/1000000)⟩, ⟨236, true, (291/3125)⟩, ⟨346, true, (175167/1000000)⟩, ⟨156, true, (21051/100000)⟩, ⟨167, true, (42473/250000)⟩, ⟨467, true, (123657/1000000)⟩, ⟨146, true, (198663/1000000)⟩, ⟨29, true, (36453/250000)⟩, ⟨149, true, (66991/200000)⟩, ⟨356, true, (349061/1000000)⟩, ⟨279, true, (324851/1000000)⟩, ⟨259, true, (14957/40000)⟩, ⟨38, true, (339461/1000000)⟩, ⟨28, true, (301377/1000000)⟩, ⟨369, true, (140097/1000000)⟩, ⟨179, true, (29791/200000)⟩, ⟨129, true, (138391/1000000)⟩, ⟨15, true, (12539/100000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 19, 22, 23, 28, 30, 35, 42, 50, 51, 53, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [24, 18, 37, 38, 27, 19], ⟨279, false, (542721/1000000)⟩⟩, ⟨.polynomial 58, [3, 36], ⟨35, true, (724467/1000000)⟩⟩, ⟨.polynomial 59, [49, 10], ⟨249, true, (723507/1000000)⟩⟩, ⟨.polynomial 82, [6, 4, 37], ⟨58, true, (441359/1000000)⟩⟩, ⟨.polynomial 86, [8, 50, 21], ⟨239, true, (326217/1000000)⟩⟩, ⟨.polynomial 0, [55, 53, 11], ⟨125, true, (39651/100000)⟩⟩, ⟨.polynomial 63, [55, 6, 40], ⟨258, true, (395943/1000000)⟩⟩, ⟨.polynomial 65, [55, 54, 14], ⟨127, true, (88973/250000)⟩⟩]
def state85 : List Endpoint := [⟨127, true, (88973/250000)⟩, ⟨258, true, (395943/1000000)⟩, ⟨125, true, (39651/100000)⟩, ⟨239, true, (326217/1000000)⟩, ⟨58, true, (441359/1000000)⟩, ⟨249, true, (723507/1000000)⟩, ⟨35, true, (724467/1000000)⟩, ⟨279, false, (542721/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 2, [31, 4, 23, 28, 39], ⟨18, true, (202829/1000000)⟩⟩, ⟨.polynomial 87, [31, 55, 4, 56, 8], ⟨236, true, (93123/1000000)⟩⟩, ⟨.polynomial 15, [25, 50, 6, 54, 36], ⟨48, true, (136837/1000000)⟩⟩, ⟨.polynomial 16, [21, 22, 63, 8, 41], ⟨129, true, (6921/50000)⟩⟩, ⟨.polynomial 20, [23, 28, 0, 1, 9, 3, 40], ⟨89, true, (152213/500000)⟩⟩, ⟨.polynomial 21, [63, 0, 59, 9, 27, 64, 45], ⟨569, true, (93991/500000)⟩⟩, ⟨.polynomial 22, [61, 1, 27, 65, 60, 15, 46], ⟨679, true, (138903/1000000)⟩⟩, ⟨.polynomial 24, [68, 8, 66, 36, 30, 65, 48], ⟨368, true, (153467/1000000)⟩⟩]
def state86 : List Endpoint := [⟨368, true, (153467/1000000)⟩, ⟨679, true, (138903/1000000)⟩, ⟨569, true, (93991/500000)⟩, ⟨89, true, (152213/500000)⟩, ⟨129, true, (6921/50000)⟩, ⟨48, true, (136837/1000000)⟩, ⟨236, true, (93123/1000000)⟩, ⟨18, true, (202829/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 26, [54, 30, 53, 10, 27, 65, 45], ⟨179, true, (148987/1000000)⟩⟩, ⟨.polynomial 29, [28, 7, 5, 22, 14, 59, 45], ⟨369, true, (70059/500000)⟩⟩, ⟨.polynomial 31, [30, 56, 53, 63, 61, 27, 43], ⟨367, true, (163067/1000000)⟩⟩, ⟨.polynomial 75, [13, 56, 11, 58, 68, 30, 46], ⟨157, true, (11539/100000)⟩⟩, ⟨.polynomial 40, [73, 71, 4], ⟨38, true, (339467/1000000)⟩⟩, ⟨.polynomial 85, [11, 67, 3], ⟨239, true, (326241/1000000)⟩⟩, ⟨.polynomial 45, [72, 68, 8], ⟨259, true, (186991/500000)⟩⟩, ⟨.polynomial 48, [70, 69, 8], ⟨279, true, (324903/1000000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (324903/1000000)⟩, ⟨259, true, (186991/500000)⟩, ⟨239, true, (326241/1000000)⟩, ⟨38, true, (339467/1000000)⟩, ⟨157, true, (11539/100000)⟩, ⟨367, true, (163067/1000000)⟩, ⟨369, true, (70059/500000)⟩, ⟨179, true, (148987/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨279, true, (324903/1000000)⟩, ⟨259, true, (186991/500000)⟩, ⟨239, true, (326241/1000000)⟩, ⟨38, true, (339467/1000000)⟩, ⟨157, true, (11539/100000)⟩, ⟨367, true, (163067/1000000)⟩, ⟨179, true, (148987/1000000)⟩, ⟨679, true, (138903/1000000)⟩, ⟨249, true, (723507/1000000)⟩, ⟨35, true, (724467/1000000)⟩, ⟨279, false, (542721/1000000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 7, 9, 21, 22, 23, 45, 46, 47, 59, 60, 61, 62, 65, 67, 68, 70, 71, 75, 76, 77, 78, 79] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 51, [19, 5, 14], ⟨356, true, (349067/1000000)⟩⟩, ⟨.polynomial 78, [19, 18, 5], ⟨145, true, (30139/100000)⟩⟩, ⟨.polynomial 52, [19, 18, 8], ⟨149, true, (334987/1000000)⟩⟩, ⟨.polynomial 88, [1], ⟨134, false, (69861/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [14, 11, 25, 26, 16, 6], ⟨236, true, (11641/125000)⟩⟩]
def state88 : List Endpoint := [⟨236, true, (11641/125000)⟩, ⟨134, false, (69861/100000)⟩, ⟨149, true, (334987/1000000)⟩, ⟨145, true, (30139/100000)⟩, ⟨356, true, (349067/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-339467/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-724467/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-61061/200000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-403227/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-723507/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-186991/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((69861/100000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-334987/1000000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11641/125000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-324903/1000000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-349067/1000000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[0])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (339467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((339467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (724467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((724467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (61061/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((61061/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (403227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((403227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (723507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((723507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (186991/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((186991/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (69861/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((69861/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (334987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((334987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (11641/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11641/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (324903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((324903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (349067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((349067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]

def terminalBox : Box := [((86599/500000),(12831/25000)), ((130721/1000000),(111949/250000)), ((588491/1000000),(105443/125000)), ((433543/1000000),(801959/1000000)), ((126067/250000),(105443/125000)), ((559117/1000000),(869613/1000000)), ((111643/500000),(499713/1000000)), ((86599/500000),(11297/25000)), ((455189/1000000),(757439/1000000)), ((22163/40000),(6793/8000)), ((403683/500000),1), ((103773/500000),(31657/55000)), ((130721/1000000),(474231/1000000)), ((83189/100000),1)]

def box0 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(7359/15625)), ((55771/100000),(216831/250000)), ((53059/125000),(874203/1000000)), ((248807/500000),(874203/1000000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((1239/10000),(231809/500000)), ((52461/125000),(220/251)), ((132659/250000),(220/251)), ((141783/200000),1), ((173249/1000000),(31657/55000)), ((7727/62500),(483753/1000000)), ((396823/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(173249/1000000)⟩, ⟨1,2,true,(55771/100000)⟩, ⟨2,0,false,(263431/500000)⟩, ⟨3,1,false,(7359/15625)⟩, ⟨4,12,false,(483753/1000000)⟩, ⟨4,13,true,(396823/500000)⟩, ⟨5,4,true,(248807/500000)⟩, ⟨6,2,false,(216831/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(7359/15625)), ((55771/100000),(216831/250000)), ((53059/125000),(207857/250000)), ((248807/500000),(874203/1000000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((125223/1000000),(231801/500000)), ((89707/200000),(390177/500000)), ((132659/250000),(220/251)), ((150349/200000),1), ((173249/1000000),(31657/55000)), ((7727/62500),(483753/1000000)), ((814521/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(150349/200000)⟩, ⟨7,3,false,(207857/250000)⟩, ⟨8,13,true,(814521/1000000)⟩, ⟨9,7,true,(125223/1000000)⟩, ⟨10,8,true,(425123/1000000)⟩, ⟨11,7,false,(231801/500000)⟩, ⟨12,8,false,(390177/500000)⟩, ⟨13,8,true,(89707/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125051/1000000),(263431/500000)), ((124259/1000000),(7359/15625)), ((55771/100000),(429351/500000)), ((53059/125000),(207857/250000)), ((248807/500000),(429351/500000)), ((132783/250000),(436741/500000)), ((27079/125000),(521447/1000000)), ((125223/1000000),(231801/500000)), ((89707/200000),(390177/500000)), ((132659/250000),(220/251)), ((150349/200000),1), ((173249/1000000),(31657/55000)), ((124259/1000000),(483753/1000000)), ((814521/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,false,(521447/1000000)⟩, ⟨15,4,false,(216831/250000)⟩, ⟨16,0,true,(125051/1000000)⟩, ⟨17,2,false,(429351/500000)⟩, ⟨18,4,false,(429351/500000)⟩, ⟨19,5,false,(436741/500000)⟩, ⟨20,12,true,(124259/1000000)⟩, ⟨21,1,true,(124259/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63313/500000),(263431/500000)), ((124521/1000000),(7359/15625)), ((574989/1000000),(429351/500000)), ((424783/1000000),(207857/250000)), ((248807/500000),(429351/500000)), ((270501/500000),(436741/500000)), ((27079/125000),(521447/1000000)), ((125223/1000000),(231801/500000)), ((4491/10000),(390177/500000)), ((132659/250000),(220/251)), ((150349/200000),1), ((95427/500000),(31657/55000)), ((124259/1000000),(483753/1000000)), ((814521/1000000),1)]
def cutGroup3 : List Cut := [⟨22,0,true,(125223/1000000)⟩, ⟨23,3,true,(424783/1000000)⟩, ⟨24,5,true,(270501/500000)⟩, ⟨25,8,true,(4491/10000)⟩, ⟨26,0,true,(63313/500000)⟩, ⟨27,1,true,(124521/1000000)⟩, ⟨0,11,true,(95427/500000)⟩, ⟨1,2,true,(574989/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63313/500000),(25897/50000)), ((124521/1000000),(18219/40000)), ((574989/1000000),(427409/500000)), ((424783/1000000),(207857/250000)), ((498503/1000000),(429351/500000)), ((270501/500000),(436741/500000)), ((27079/125000),(521447/1000000)), ((125223/1000000),(231801/500000)), ((4491/10000),(390177/500000)), ((132659/250000),(220/251)), ((156881/200000),1), ((95427/500000),(31657/55000)), ((124521/1000000),(96457/200000)), ((205841/250000),1)]
def cutGroup4 : List Cut := [⟨2,0,false,(25897/50000)⟩, ⟨28,12,true,(124521/1000000)⟩, ⟨3,1,false,(18219/40000)⟩, ⟨4,12,false,(96457/200000)⟩, ⟨4,13,true,(205841/250000)⟩, ⟨5,4,true,(498503/1000000)⟩, ⟨6,2,false,(427409/500000)⟩, ⟨6,10,true,(156881/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63313/500000),(25897/50000)), ((124521/1000000),(18219/40000)), ((574989/1000000),(427409/500000)), ((424783/1000000),(815109/1000000)), ((498503/1000000),(429351/500000)), ((270501/500000),(873329/1000000)), ((217521/1000000),(521447/1000000)), ((79089/500000),(227499/500000)), ((4491/10000),(765223/1000000)), ((54331/100000),(220/251)), ((156881/200000),1), ((95427/500000),(31657/55000)), ((124521/1000000),(96457/200000)), ((205841/250000),1)]
def cutGroup5 : List Cut := [⟨7,3,false,(815109/1000000)⟩, ⟨29,5,false,(873329/1000000)⟩, ⟨9,7,true,(797/6250)⟩, ⟨30,9,true,(54331/100000)⟩, ⟨31,7,true,(79089/500000)⟩, ⟨11,7,false,(227499/500000)⟩, ⟨32,6,true,(217521/1000000)⟩, ⟨12,8,false,(765223/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25469/200000),(25897/50000)), ((124521/1000000),(18219/40000)), ((574989/1000000),(851023/1000000)), ((42491/100000),(815109/1000000)), ((498503/1000000),(851023/1000000)), ((270501/500000),(873329/1000000)), ((217521/1000000),(507519/1000000)), ((79089/500000),(227499/500000)), ((28089/62500),(765223/1000000)), ((54331/100000),(214309/250000)), ((156881/200000),1), ((95427/500000),(31657/55000)), ((124521/1000000),(96457/200000)), ((205841/250000),1)]
def cutGroup6 : List Cut := [⟨33,9,false,(214309/250000)⟩, ⟨13,8,true,(28089/62500)⟩, ⟨14,6,false,(507519/1000000)⟩, ⟨15,4,false,(427409/500000)⟩, ⟨34,3,true,(42491/100000)⟩, ⟨16,0,true,(25469/200000)⟩, ⟨17,2,false,(851023/1000000)⟩, ⟨18,4,false,(851023/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((79089/500000),(25897/50000)), ((65143/500000),(18219/40000)), ((574989/1000000),(851023/1000000)), ((425089/1000000),(815109/1000000)), ((498503/1000000),(851023/1000000)), ((550813/1000000),(87199/100000)), ((217521/1000000),(507519/1000000)), ((79089/500000),(227499/500000)), ((450091/1000000),(765223/1000000)), ((54331/100000),(214309/250000)), ((156881/200000),1), ((95427/500000),(31657/55000)), ((124891/1000000),(96457/200000)), ((205841/250000),1)]
def cutGroup7 : List Cut := [⟨19,5,false,(87199/100000)⟩, ⟨20,12,true,(124891/1000000)⟩, ⟨21,1,true,(124891/1000000)⟩, ⟨22,0,true,(79089/500000)⟩, ⟨23,3,true,(425089/1000000)⟩, ⟨24,5,true,(550813/1000000)⟩, ⟨25,8,true,(450091/1000000)⟩, ⟨27,1,true,(65143/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((79089/500000),(12831/25000)), ((65143/500000),(111949/250000)), ((588491/1000000),(851023/1000000)), ((425089/1000000),(815109/1000000)), ((126067/250000),(851023/1000000)), ((550813/1000000),(87199/100000)), ((217521/1000000),(507519/1000000)), ((79089/500000),(227499/500000)), ((450091/1000000),(765223/1000000)), ((54331/100000),(214309/250000)), ((156881/200000),1), ((103773/500000),(31657/55000)), ((65143/500000),(474231/1000000)), ((83189/100000),1)]
def cutGroup8 : List Cut := [⟨0,11,true,(103773/500000)⟩, ⟨1,2,true,(588491/1000000)⟩, ⟨2,0,false,(12831/25000)⟩, ⟨28,12,true,(65143/500000)⟩, ⟨3,1,false,(111949/250000)⟩, ⟨4,12,false,(474231/1000000)⟩, ⟨4,13,true,(83189/100000)⟩, ⟨5,4,true,(126067/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((79089/500000),(12831/25000)), ((65143/500000),(111949/250000)), ((588491/1000000),(84693/100000)), ((433543/1000000),(801959/1000000)), ((126067/250000),(851023/1000000)), ((550813/1000000),(435483/500000)), ((217521/1000000),(507519/1000000)), ((86599/500000),(11297/25000)), ((450091/1000000),(765223/1000000)), ((22163/40000),(214309/250000)), ((403683/500000),1), ((103773/500000),(31657/55000)), ((65143/500000),(474231/1000000)), ((83189/100000),1)]
def cutGroup9 : List Cut := [⟨6,2,false,(84693/100000)⟩, ⟨6,3,true,(433543/1000000)⟩, ⟨6,10,true,(403683/500000)⟩, ⟨7,3,false,(801959/1000000)⟩, ⟨29,5,false,(435483/500000)⟩, ⟨30,9,true,(22163/40000)⟩, ⟨31,7,true,(86599/500000)⟩, ⟨11,7,false,(11297/25000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((79089/500000),(12831/25000)), ((65143/500000),(111949/250000)), ((588491/1000000),(105443/125000)), ((433543/1000000),(801959/1000000)), ((126067/250000),(105443/125000)), ((550813/1000000),(435483/500000)), ((111643/500000),(499713/1000000)), ((86599/500000),(11297/25000)), ((455189/1000000),(757439/1000000)), ((22163/40000),(6793/8000)), ((403683/500000),1), ((103773/500000),(31657/55000)), ((65143/500000),(474231/1000000)), ((83189/100000),1)]
def cutGroup10 : List Cut := [⟨32,6,true,(111643/500000)⟩, ⟨12,8,false,(757439/1000000)⟩, ⟨33,9,false,(6793/8000)⟩, ⟨13,8,true,(455189/1000000)⟩, ⟨14,6,false,(499713/1000000)⟩, ⟨15,4,false,(84693/100000)⟩, ⟨17,2,false,(105443/125000)⟩, ⟨18,4,false,(105443/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,5,false,(869613/1000000)⟩, ⟨20,12,true,(130721/1000000)⟩, ⟨21,1,true,(130721/1000000)⟩, ⟨22,0,true,(86599/500000)⟩, ⟨24,5,true,(559117/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  exact coordinate_bounds p hbox hs hstate88


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-51530446469/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1491705837/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15676467193/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20716184349/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-252246120681/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6241220677/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((2176124423/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1267982769/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-22243019869/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-91673928283/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-319044234071/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((89105091381/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-13376962601/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (250217041797/500000000000)⟩, ⟨459, false, (430085396271/1000000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨356, false, (310129/500000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨129, false, (94156843931/200000000000)⟩, ⟨127, false, (656000589259/1000000000000)⟩, ⟨259, false, (712823/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨123, false, (619880147499/1000000000000)⟩, ⟨235, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨14, false, (139283/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨13, false, (14686417369/25000000000)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨27, false, (26957797591/50000000000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨349, true, (290267247799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (339577477999/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (125236514217/550000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (902284262021/2750000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (65281737879/200000000000)⟩, ⟨29, true, (10874549269/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (250217041797/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((250217041797/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (430085396271/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((430085396271/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (34175637141/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((34175637141/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (637054823379/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((637054823379/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (25299242511/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((25299242511/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (310129/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((310129/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (105443/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((105443/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (77862177143/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((77862177143/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (479052392857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((479052392857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (869279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((869279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (94156843931/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((94156843931/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (656000589259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((656000589259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (712823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((712823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (869279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((869279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (430384600733/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((430384600733/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (712823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((712823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (619880147499/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((619880147499/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (712823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((712823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (50592587671/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((50592587671/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (158553888251/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((158553888251/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (139283/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((139283/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (389789863513/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((389789863513/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1215646237/2148437500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1215646237/2148437500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (14686417369/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((14686417369/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (105443/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((105443/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (94598397517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((94598397517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (4650562957/8593750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((4650562957/8593750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (26957797591/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((26957797591/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4068185647/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4068185647/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (515249584301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-515249584301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (290267247799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-290267247799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (28324362859/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-28324362859/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (19557/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-19557/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (339577477999/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-339577477999/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (62860683137/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-62860683137/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (125236514217/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-125236514217/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (902284262021/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-902284262021/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (65281737879/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-65281737879/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (10874549269/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-10874549269/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (1,[346, 25]), (-1,[46, 235]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(-1,[567, 148]), (1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(1,[247, 178]), (-1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    signed_clause hs C97.terms (by
      have h := p.upper_area.1
      norm_num [C97.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 81, 85, 82, 26], ⟨18, true, (69639/500000)⟩⟩, ⟨.polynomial 1, [90, 79, 89, 81, 24], ⟨15, true, (58037/500000)⟩⟩, ⟨.polynomial 2, [91, 78, 89, 83, 26], ⟨56, true, (167993/1000000)⟩⟩, ⟨.polynomial 3, [75, 70, 74, 71, 12], ⟨234, true, (3253/31250)⟩⟩, ⟨.polynomial 4, [93, 58, 89, 60, 31], ⟨358, true, (142963/1000000)⟩⟩, ⟨.polynomial 5, [1, 41, 72, 59, 12], ⟨248, true, (47663/500000)⟩⟩, ⟨.polynomial 6, [0, 48, 73, 49, 21], ⟨489, true, (106387/1000000)⟩⟩, ⟨.polynomial 7, [76, 44, 74, 48, 7], ⟨247, true, (222427/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (222427/1000000)⟩, ⟨489, true, (106387/1000000)⟩, ⟨248, true, (47663/500000)⟩, ⟨358, true, (142963/1000000)⟩, ⟨234, true, (3253/31250)⟩, ⟨56, true, (167993/1000000)⟩, ⟨15, true, (58037/500000)⟩, ⟨18, true, (69639/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 51, 62, 53, 16], ⟨148, true, (71071/500000)⟩⟩, ⟨.polynomial 9, [64, 46, 62, 50, 9], ⟨347, true, (138163/1000000)⟩⟩, ⟨.polynomial 10, [99, 43, 7, 60, 15], ⟨57, true, (25849/200000)⟩⟩, ⟨.polynomial 11, [77, 61, 75, 63, 29], ⟨157, true, (55763/500000)⟩⟩, ⟨.polynomial 12, [100, 52, 90, 67, 15], ⟨14, true, (188347/1000000)⟩⟩, ⟨.polynomial 12, [101, 53, 91, 68, 34], ⟨139, true, (172293/1000000)⟩⟩, ⟨.polynomial 13, [99, 57, 95, 68, 18], ⟨48, true, (15343/125000)⟩⟩, ⟨.polynomial 14, [106, 55, 93, 82, 35], ⟨129, true, (29921/250000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (29921/250000)⟩, ⟨48, true, (15343/125000)⟩, ⟨139, true, (172293/1000000)⟩, ⟨14, true, (188347/1000000)⟩, ⟨157, true, (55763/500000)⟩, ⟨57, true, (25849/200000)⟩, ⟨347, true, (138163/1000000)⟩, ⟨148, true, (71071/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [71, 5, 57, 105, 6, 14, 38], ⟨137, true, (201669/1000000)⟩⟩, ⟨.polynomial 16, [57, 111, 1, 101, 84, 96, 31], ⟨69, true, (14757/125000)⟩⟩, ⟨.polynomial 17, [12, 0, 11, 112, 85, 94, 27], ⟨46, true, (3943/40000)⟩⟩, ⟨.polynomial 18, [62, 105, 14, 102, 73, 8, 27], ⟨78, true, (107007/1000000)⟩⟩, ⟨.polynomial 19, [80, 95, 77, 96, 78, 0, 48], ⟨679, true, (26367/250000)⟩⟩, ⟨.polynomial 20, [111, 86, 2, 95, 108, 91, 51], ⟨346, true, (128751/1000000)⟩⟩, ⟨.polynomial 21, [109, 85, 98, 96, 107, 87, 52], ⟨368, true, (29897/250000)⟩⟩, ⟨.polynomial 22, [64, 86, 61, 89, 14, 87, 38], ⟨178, true, (102531/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (102531/1000000)⟩, ⟨368, true, (29897/250000)⟩, ⟨346, true, (128751/1000000)⟩, ⟨679, true, (26367/250000)⟩, ⟨78, true, (107007/1000000)⟩, ⟨46, true, (3943/40000)⟩, ⟨69, true, (14757/125000)⟩, ⟨137, true, (201669/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [65, 86, 61, 90, 64, 88, 39], ⟨179, true, (120977/1000000)⟩⟩, ⟨.polynomial 24, [64, 116, 101, 92, 10, 83, 34], ⟨46, true, (99013/1000000)⟩⟩, ⟨.polynomial 25, [81, 84, 74, 93, 4, 10, 42], ⟨146, true, (21411/125000)⟩⟩, ⟨.polynomial 26, [92, 13, 85, 79, 89, 75, 44], ⟨569, true, (145009/1000000)⟩⟩, ⟨.polynomial 27, [68, 101, 12, 6, 95, 76, 42], ⟨369, true, (123027/1000000)⟩⟩, ⟨.polynomial 28, [103, 70, 79, 98, 93, 84, 31], ⟨237, true, (105029/500000)⟩⟩, ⟨.polynomial 29, [81, 71, 63, 85, 80, 3, 32], ⟨367, true, (153661/1000000)⟩⟩, ⟨.polynomial 30, [64, 22, 62, 4, 63, 72, 33], ⟨678, true, (50379/500000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (50379/500000)⟩, ⟨367, true, (153661/1000000)⟩, ⟨237, true, (105029/500000)⟩, ⟨369, true, (123027/1000000)⟩, ⟨569, true, (145009/1000000)⟩, ⟨146, true, (21411/125000)⟩, ⟨46, true, (99013/1000000)⟩, ⟨179, true, (120977/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [121, 73, 30, 22, 120, 76, 38], ⟨47, true, (31571/250000)⟩⟩, ⟨.polynomial 32, [120, 68, 10, 31, 109, 85, 57], ⟨156, true, (6203/40000)⟩⟩, ⟨.polynomial 33, [86, 111, 32, 3, 122, 67, 60], ⟨167, true, (108709/1000000)⟩⟩, ⟨.polynomial 34, [87, 111, 33, 12, 123, 67, 61], ⟨168, true, (165539/1000000)⟩⟩, ⟨.polynomial 35, [76, 95, 20, 75, 103, 0, 50], ⟨689, true, (176541/1000000)⟩⟩, ⟨.polynomial 36, [126, 13, 35, 84, 125, 68, 43], ⟨78, true, (12791/100000)⟩⟩, ⟨.polynomial 37, [64, 27, 88], ⟨37, false, (621299/1000000)⟩⟩, ⟨.polynomial 38, [126, 115, 16], ⟨38, true, (76397/250000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (76397/250000)⟩, ⟨37, false, (621299/1000000)⟩, ⟨78, true, (12791/100000)⟩, ⟨689, true, (176541/1000000)⟩, ⟨168, true, (165539/1000000)⟩, ⟨167, true, (108709/1000000)⟩, ⟨156, true, (6203/40000)⟩, ⟨47, true, (31571/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (76397/250000)⟩, ⟨37, false, (621299/1000000)⟩, ⟨78, true, (12791/100000)⟩, ⟨689, true, (176541/1000000)⟩, ⟨168, true, (165539/1000000)⟩, ⟨167, true, (108709/1000000)⟩, ⟨156, true, (6203/40000)⟩, ⟨47, true, (31571/250000)⟩, ⟨678, true, (50379/500000)⟩, ⟨367, true, (153661/1000000)⟩, ⟨237, true, (105029/500000)⟩, ⟨369, true, (123027/1000000)⟩, ⟨569, true, (145009/1000000)⟩, ⟨46, true, (99013/1000000)⟩, ⟨179, true, (120977/1000000)⟩, ⟨178, true, (102531/1000000)⟩, ⟨679, true, (26367/250000)⟩, ⟨137, true, (201669/1000000)⟩, ⟨129, true, (29921/250000)⟩, ⟨48, true, (15343/125000)⟩, ⟨139, true, (172293/1000000)⟩, ⟨14, true, (188347/1000000)⟩, ⟨157, true, (55763/500000)⟩, ⟨57, true, (25849/200000)⟩, ⟨347, true, (138163/1000000)⟩, ⟨148, true, (71071/500000)⟩, ⟨247, true, (222427/1000000)⟩, ⟨248, true, (47663/500000)⟩, ⟨358, true, (142963/1000000)⟩, ⟨56, true, (167993/1000000)⟩, ⟨15, true, (58037/500000)⟩, ⟨18, true, (69639/500000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨459, false, (430085396271/1000000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨129, false, (94156843931/200000000000)⟩, ⟨127, false, (656000589259/1000000000000)⟩, ⟨259, false, (712823/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨123, false, (619880147499/1000000000000)⟩, ⟨235, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨13, false, (14686417369/25000000000)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨27, false, (26957797591/50000000000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (65281737879/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 77, 78, 81, 82, 83, 84, 86, 88, 89, 90, 92, 94, 95, 96, 98, 99, 100, 101, 104, 105, 109, 113, 116, 117, 118, 119, 127, 128, 129, 130, 132, 133, 134, 135, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [23, 2, 61], ⟨58, true, (70031/200000)⟩⟩, ⟨.polynomial 40, [11, 83, 74], ⟨235, true, (198029/500000)⟩⟩, ⟨.polynomial 41, [28, 84, 71], ⟨245, true, (408427/1000000)⟩⟩, ⟨.polynomial 42, [29, 47, 67], ⟨279, false, (138463/250000)⟩⟩, ⟨.polynomial 43, [87, 85, 10], ⟨125, true, (13643/40000)⟩⟩, ⟨.polynomial 44, [88, 83, 17], ⟨259, true, (331009/1000000)⟩⟩, ⟨.polynomial 45, [87, 86, 11], ⟨127, true, (294709/1000000)⟩⟩, ⟨.polynomial 46, [88, 86, 11], ⟨128, true, (351539/1000000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (351539/1000000)⟩, ⟨127, true, (294709/1000000)⟩, ⟨259, true, (331009/1000000)⟩, ⟨125, true, (13643/40000)⟩, ⟨279, false, (138463/250000)⟩, ⟨245, true, (408427/1000000)⟩, ⟨235, true, (198029/500000)⟩, ⟨58, true, (70031/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [88, 86, 24], ⟨279, true, (72867/250000)⟩⟩, ⟨.polynomial 48, [88, 87, 12], ⟨289, true, (362541/1000000)⟩⟩, ⟨.polynomial 49, [34, 80, 74], ⟨349, true, (324163/1000000)⟩⟩, ⟨.polynomial 50, [84, 20, 73], ⟨356, true, (339661/1000000)⟩⟩, ⟨.polynomial 51, [78, 76, 26], ⟨149, true, (306977/1000000)⟩⟩, ⟨.polynomial 52, [35, 74, 28], ⟨158, true, (307057/1000000)⟩⟩, ⟨.polynomial 53, [76, 75, 22], ⟨568, true, (143379/500000)⟩⟩, ⟨.polynomial 54, [9, 75], ⟨59, true, (30099/250000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (30099/250000)⟩, ⟨568, true, (143379/500000)⟩, ⟨158, true, (307057/1000000)⟩, ⟨149, true, (306977/1000000)⟩, ⟨356, true, (339661/1000000)⟩, ⟨349, true, (324163/1000000)⟩, ⟨289, true, (362541/1000000)⟩, ⟨279, true, (72867/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [111, 12], ⟨29, true, (127949/1000000)⟩⟩, ⟨.polynomial 56, [108, 18], ⟨17, true, (54777/500000)⟩⟩, ⟨.polynomial 57, [16, 64], ⟨234, true, (64461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [78, 99, 106, 115, 112, 0, 43], ⟨346, true, (8229/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 99, 106, 116, 41, 104, 45], ⟨146, true, (212077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 100, 107, 117, 28, 47, 86], ⟨467, true, (60481/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 101, 108, 118, 4, 15, 37], ⟨167, true, (34191/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [80, 3, 36, 113, 111, 43, 10], ⟨169, true, (129669/1000000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (129669/1000000)⟩, ⟨167, true, (34191/250000)⟩, ⟨467, true, (60481/500000)⟩, ⟨146, true, (212077/1000000)⟩, ⟨346, true, (8229/50000)⟩, ⟨234, true, (64461/500000)⟩, ⟨17, true, (54777/500000)⟩, ⟨29, true, (127949/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [80, 12, 53, 114, 24, 52], ⟨368, true, (138809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 96, 114, 115, 44, 100, 50], ⟨468, true, (6593/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [80, 1, 112, 116, 118, 25], ⟨56, true, (85809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 2, 113, 117, 83, 55], ⟨356, false, (135689/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [82, 3, 114, 118, 58, 102, 14], ⟨156, true, (13317/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [81, 98, 52, 36, 117, 16, 92], ⟨179, true, (3327/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [79, 103, 112, 40, 25, 104], ⟨157, true, (55861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [79, 102, 112, 116, 25, 103, 94], ⟨569, true, (156613/1000000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (156613/1000000)⟩, ⟨157, true, (55861/500000)⟩, ⟨179, true, (3327/25000)⟩, ⟨156, true, (13317/62500)⟩, ⟨356, false, (135689/250000)⟩, ⟨56, true, (85809/500000)⟩, ⟨468, true, (6593/62500)⟩, ⟨368, true, (138809/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (156613/1000000)⟩, ⟨157, true, (55861/500000)⟩, ⟨179, true, (3327/25000)⟩, ⟨156, true, (13317/62500)⟩, ⟨356, false, (135689/250000)⟩, ⟨56, true, (85809/500000)⟩, ⟨468, true, (6593/62500)⟩, ⟨368, true, (138809/1000000)⟩, ⟨169, true, (129669/1000000)⟩, ⟨167, true, (34191/250000)⟩, ⟨467, true, (60481/500000)⟩, ⟨146, true, (212077/1000000)⟩, ⟨234, true, (64461/500000)⟩, ⟨29, true, (127949/1000000)⟩, ⟨59, true, (30099/250000)⟩, ⟨568, true, (143379/500000)⟩, ⟨149, true, (306977/1000000)⟩, ⟨356, true, (339661/1000000)⟩, ⟨349, true, (324163/1000000)⟩, ⟨289, true, (362541/1000000)⟩, ⟨279, true, (72867/250000)⟩, ⟨128, true, (351539/1000000)⟩, ⟨245, true, (408427/1000000)⟩, ⟨235, true, (198029/500000)⟩, ⟨58, true, (70031/200000)⟩, ⟨168, true, (165539/1000000)⟩, ⟨367, true, (153661/1000000)⟩, ⟨369, true, (123027/1000000)⟩, ⟨46, true, (99013/1000000)⟩, ⟨137, true, (201669/1000000)⟩, ⟨129, true, (29921/250000)⟩, ⟨48, true, (15343/125000)⟩, ⟨347, true, (138163/1000000)⟩, ⟨148, true, (71071/500000)⟩, ⟨248, true, (47663/500000)⟩, ⟨15, true, (58037/500000)⟩, ⟨18, true, (69639/500000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨459, false, (430085396271/1000000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨129, false, (94156843931/200000000000)⟩, ⟨127, false, (656000589259/1000000000000)⟩, ⟨259, false, (712823/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨123, false, (619880147499/1000000000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 29, 30, 31, 36, 41, 43, 45, 49, 50, 51, 56, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124, 126, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 72, 80, 84, 20, 71, 2], ⟨679, true, (128789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 28, 79, 85, 93, 89, 87], ⟨16, true, (58633/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [50, 2, 80, 84, 53, 40], ⟨456, false, (141517/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [50, 12, 82, 83, 15, 79, 35], ⟨346, true, (88101/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 5, 33, 77, 79, 73, 37], ⟨478, true, (98417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 69, 31, 78, 94, 10], ⟨57, true, (148321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [10, 70, 32, 79, 94, 41, 4], ⟨17, true, (28839/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 71, 33, 80, 81, 10], ⟨157, true, (31199/250000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (31199/250000)⟩, ⟨17, true, (28839/200000)⟩, ⟨57, true, (148321/1000000)⟩, ⟨478, true, (98417/1000000)⟩, ⟨346, true, (88101/500000)⟩, ⟨456, false, (141517/250000)⟩, ⟨16, true, (58633/500000)⟩, ⟨679, true, (128789/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 0, 75, 78, 36, 13, 6], ⟨67, true, (22893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 1, 76, 79, 40, 33, 45], ⟨78, true, (164233/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 2, 77, 80, 6, 27, 82], ⟨367, true, (7697/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 3, 78, 81, 17, 26, 36], ⟨678, true, (146531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [9, 76, 22, 82, 28, 77, 20], ⟨179, true, (67089/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [50, 0, 79, 80, 63, 59], ⟨127, false, (628331/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [51, 1, 80, 81, 48, 35, 33], ⟨278, true, (192599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [52, 2, 81, 82, 64, 45], ⟨279, false, (261973/500000)⟩⟩]
def state10 : List Endpoint := [⟨279, false, (261973/500000)⟩, ⟨278, true, (192599/1000000)⟩, ⟨127, false, (628331/1000000)⟩, ⟨179, true, (67089/500000)⟩, ⟨678, true, (146531/1000000)⟩, ⟨367, true, (7697/50000)⟩, ⟨78, true, (164233/1000000)⟩, ⟨67, true, (22893/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [53, 3, 82, 83, 92, 34], ⟨347, true, (72231/500000)⟩⟩, ⟨.polynomial 58, [8, 81], ⟨35, true, (142863/200000)⟩⟩, ⟨.polynomial 59, [97, 28], ⟨249, true, (180203/250000)⟩⟩, ⟨.polynomial 60, [110, 10, 98], ⟨27, true, (60093/200000)⟩⟩, ⟨.polynomial 61, [107, 18, 92], ⟨13, true, (151633/500000)⟩⟩, ⟨.polynomial 62, [108, 106, 28], ⟨38, true, (324809/1000000)⟩⟩, ⟨.polynomial 63, [16, 12, 85], ⟨58, true, (202777/500000)⟩⟩, ⟨.polynomial 64, [105, 103, 26], ⟨125, true, (12471/31250)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (12471/31250)⟩, ⟨58, true, (202777/500000)⟩, ⟨38, true, (324809/1000000)⟩, ⟨13, true, (151633/500000)⟩, ⟨27, true, (60093/200000)⟩, ⟨249, true, (180203/250000)⟩, ⟨35, true, (142863/200000)⟩, ⟨347, true, (72231/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨125, true, (12471/31250)⟩, ⟨58, true, (202777/500000)⟩, ⟨38, true, (324809/1000000)⟩, ⟨13, true, (151633/500000)⟩, ⟨27, true, (60093/200000)⟩, ⟨249, true, (180203/250000)⟩, ⟨35, true, (142863/200000)⟩, ⟨347, true, (72231/500000)⟩, ⟨279, false, (261973/500000)⟩, ⟨278, true, (192599/1000000)⟩, ⟨127, false, (628331/1000000)⟩, ⟨179, true, (67089/500000)⟩, ⟨678, true, (146531/1000000)⟩, ⟨367, true, (7697/50000)⟩, ⟨78, true, (164233/1000000)⟩, ⟨157, true, (31199/250000)⟩, ⟨17, true, (28839/200000)⟩, ⟨478, true, (98417/1000000)⟩, ⟨346, true, (88101/500000)⟩, ⟨679, true, (128789/1000000)⟩, ⟨569, true, (156613/1000000)⟩, ⟨356, false, (135689/250000)⟩, ⟨468, true, (6593/62500)⟩, ⟨167, true, (34191/250000)⟩, ⟨146, true, (212077/1000000)⟩, ⟨234, true, (64461/500000)⟩, ⟨29, true, (127949/1000000)⟩, ⟨59, true, (30099/250000)⟩, ⟨245, true, (408427/1000000)⟩, ⟨235, true, (198029/500000)⟩, ⟨15, true, (58037/500000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨123, false, (619880147499/1000000000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 28, 30, 33, 35, 36, 37, 38, 46, 47, 59, 61, 63, 64, 65, 66, 67, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [71, 9, 53], ⟨258, true, (378599/1000000)⟩⟩, ⟨.polynomial 66, [73, 69, 21], ⟨259, true, (342613/1000000)⟩⟩, ⟨.polynomial 67, [72, 71, 25], ⟨127, true, (80691/250000)⟩⟩, ⟨.polynomial 68, [72, 71, 22], ⟨279, true, (314789/1000000)⟩⟩, ⟨.polynomial 69, [11, 65, 60], ⟨349, true, (165231/500000)⟩⟩, ⟨.polynomial 70, [68, 18, 59], ⟨356, true, (16997/50000)⟩⟩, ⟨.polynomial 71, [66, 63, 21], ⟨145, true, (77699/250000)⟩⟩, ⟨.polynomial 72, [64, 63, 18], ⟨149, true, (160089/500000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (160089/500000)⟩, ⟨145, true, (77699/250000)⟩, ⟨356, true, (16997/50000)⟩, ⟨349, true, (165231/500000)⟩, ⟨279, true, (314789/1000000)⟩, ⟨127, true, (80691/250000)⟩, ⟨259, true, (342613/1000000)⟩, ⟨258, true, (378599/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [62, 61, 20], ⟨568, true, (332531/1000000)⟩⟩, ⟨.polynomial 0, [12, 10, 11, 39, 58], ⟨18, true, (190497/1000000)⟩⟩, ⟨.polynomial 1, [16, 86, 13, 37, 57], ⟨15, true, (132049/1000000)⟩⟩, ⟨.polynomial 2, [17, 86, 88, 12, 59], ⟨56, true, (92031/500000)⟩⟩, ⟨.polynomial 4, [18, 77, 14, 79, 62], ⟨358, true, (15493/100000)⟩⟩, ⟨.polynomial 74, [38, 72, 41, 78, 50], ⟨248, true, (104317/1000000)⟩⟩, ⟨.polynomial 7, [87, 70, 19, 71, 45], ⟨247, true, (22741/100000)⟩⟩, ⟨.polynomial 8, [81, 74, 80, 8, 52], ⟨148, true, (29663/200000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (29663/200000)⟩, ⟨247, true, (22741/100000)⟩, ⟨248, true, (104317/1000000)⟩, ⟨358, true, (15493/100000)⟩, ⟨56, true, (92031/500000)⟩, ⟨15, true, (132049/1000000)⟩, ⟨18, true, (190497/1000000)⟩, ⟨568, true, (332531/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [82, 72, 11, 73, 47], ⟨347, true, (4551/31250)⟩⟩, ⟨.polynomial 10, [23, 71, 5, 80, 38], ⟨57, true, (76967/500000)⟩⟩, ⟨.polynomial 12, [21, 10, 94, 84, 51], ⟨14, true, (218577/1000000)⟩⟩, ⟨.polynomial 13, [21, 78, 20, 84, 53], ⟨48, true, (9229/62500)⟩⟩, ⟨.polynomial 14, [46, 12, 96, 25, 65], ⟨129, true, (136233/1000000)⟩⟩, ⟨.polynomial 75, [93, 23, 12, 102, 20, 98, 70], ⟨268, true, (114211/1000000)⟩⟩, ⟨.polynomial 15, [88, 4, 79, 28, 5, 11, 68], ⟨137, true, (901/4000)⟩⟩, ⟨.polynomial 76, [15, 101, 2, 3, 28, 13, 63], ⟨89, true, (17917/62500)⟩⟩]
def state14 : List Endpoint := [⟨89, true, (17917/62500)⟩, ⟨137, true, (901/4000)⟩, ⟨268, true, (114211/1000000)⟩, ⟨129, true, (136233/1000000)⟩, ⟨48, true, (9229/62500)⟩, ⟨14, true, (218577/1000000)⟩, ⟨57, true, (76967/500000)⟩, ⟨347, true, (4551/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [96, 0, 92, 25, 22, 99, 75], ⟨569, true, (177841/1000000)⟩⟩, ⟨.polynomial 19, [94, 1, 21, 100, 93, 39, 76], ⟨679, true, (131587/1000000)⟩⟩, ⟨.polynomial 21, [103, 25, 101, 55, 28, 98, 78], ⟨368, true, (4909/31250)⟩⟩, ⟨.polynomial 22, [84, 26, 44, 27, 11, 98, 68], ⟨178, true, (127939/1000000)⟩⟩, ⟨.polynomial 23, [85, 26, 84, 28, 20, 99, 69], ⟨179, true, (1789/12500)⟩⟩, ⟨.polynomial 24, [51, 55, 104, 34, 9, 97, 67], ⟨46, true, (2711/25000)⟩⟩, ⟨.polynomial 27, [22, 104, 9, 48, 35, 92, 70], ⟨369, true, (70179/500000)⟩⟩, ⟨.polynomial 28, [60, 88, 94, 104, 102, 97, 63], ⟨237, true, (229967/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (229967/1000000)⟩, ⟨369, true, (70179/500000)⟩, ⟨46, true, (2711/25000)⟩, ⟨179, true, (1789/12500)⟩, ⟨178, true, (127939/1000000)⟩, ⟨368, true, (4909/31250)⟩, ⟨679, true, (131587/1000000)⟩, ⟨569, true, (177841/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [26, 89, 86, 98, 95, 56, 64], ⟨367, true, (85481/500000)⟩⟩, ⟨.polynomial 31, [39, 90, 22, 16, 36, 93, 68], ⟨47, true, (16873/125000)⟩⟩, ⟨.polynomial 78, [40, 51, 21, 0, 36, 94, 78], ⟨347, true, (74999/500000)⟩⟩, ⟨.polynomial 34, [99, 110, 24, 8, 38, 26, 84], ⟨168, true, (100473/500000)⟩⟩, ⟨.polynomial 35, [28, 14, 15, 58, 41, 0, 76], ⟨689, true, (227451/1000000)⟩⟩, ⟨.polynomial 79, [116, 112, 15], ⟨28, true, (300211/1000000)⟩⟩, ⟨.polynomial 80, [115, 8, 56], ⟨34, true, (188821/500000)⟩⟩, ⟨.polynomial 38, [116, 114, 12], ⟨38, true, (21443/62500)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (21443/62500)⟩, ⟨34, true, (188821/500000)⟩, ⟨28, true, (300211/1000000)⟩, ⟨689, true, (227451/1000000)⟩, ⟨168, true, (100473/500000)⟩, ⟨347, true, (74999/500000)⟩, ⟨47, true, (16873/125000)⟩, ⟨367, true, (85481/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨38, true, (21443/62500)⟩, ⟨34, true, (188821/500000)⟩, ⟨28, true, (300211/1000000)⟩, ⟨689, true, (227451/1000000)⟩, ⟨168, true, (100473/500000)⟩, ⟨347, true, (74999/500000)⟩, ⟨47, true, (16873/125000)⟩, ⟨367, true, (85481/500000)⟩, ⟨237, true, (229967/1000000)⟩, ⟨369, true, (70179/500000)⟩, ⟨46, true, (2711/25000)⟩, ⟨179, true, (1789/12500)⟩, ⟨178, true, (127939/1000000)⟩, ⟨679, true, (131587/1000000)⟩, ⟨569, true, (177841/1000000)⟩, ⟨137, true, (901/4000)⟩, ⟨268, true, (114211/1000000)⟩, ⟨129, true, (136233/1000000)⟩, ⟨48, true, (9229/62500)⟩, ⟨14, true, (218577/1000000)⟩, ⟨57, true, (76967/500000)⟩, ⟨148, true, (29663/200000)⟩, ⟨247, true, (22741/100000)⟩, ⟨248, true, (104317/1000000)⟩, ⟨358, true, (15493/100000)⟩, ⟨56, true, (92031/500000)⟩, ⟨15, true, (132049/1000000)⟩, ⟨18, true, (190497/1000000)⟩, ⟨568, true, (332531/1000000)⟩, ⟨127, true, (80691/250000)⟩, ⟨13, true, (151633/500000)⟩, ⟨27, true, (60093/200000)⟩, ⟨35, true, (142863/200000)⟩, ⟨279, false, (261973/500000)⟩, ⟨127, false, (628331/1000000)⟩, ⟨78, true, (164233/1000000)⟩, ⟨157, true, (31199/250000)⟩, ⟨17, true, (28839/200000)⟩, ⟨478, true, (98417/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨123, false, (619880147499/1000000000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 37, 43, 44, 46, 48, 50, 54, 55, 56, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [20, 35, 61], ⟨58, true, (411167/1000000)⟩⟩, ⟨.polynomial 40, [9, 80, 72], ⟨235, true, (415967/1000000)⟩⟩, ⟨.polynomial 81, [84, 78, 11], ⟨239, true, (163179/500000)⟩⟩, ⟨.polynomial 41, [25, 82, 71], ⟨245, true, (41341/100000)⟩⟩, ⟨.polynomial 44, [84, 80, 18], ⟨259, true, (363841/1000000)⟩⟩, ⟨.polynomial 46, [83, 21, 9], ⟨128, true, (408157/1000000)⟩⟩, ⟨.polynomial 47, [83, 82, 19], ⟨279, true, (317587/1000000)⟩⟩, ⟨.polynomial 48, [23, 83, 10], ⟨289, true, (217331/500000)⟩⟩]
def state17 : List Endpoint := [⟨289, true, (217331/500000)⟩, ⟨279, true, (317587/1000000)⟩, ⟨128, true, (408157/1000000)⟩, ⟨259, true, (363841/1000000)⟩, ⟨245, true, (41341/100000)⟩, ⟨239, true, (163179/500000)⟩, ⟨235, true, (415967/1000000)⟩, ⟨58, true, (411167/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [79, 15, 70], ⟨356, true, (178481/500000)⟩⟩, ⟨.polynomial 51, [74, 73, 20], ⟨149, true, (2057/6250)⟩⟩, ⟨.polynomial 52, [46, 71, 22], ⟨158, true, (69147/200000)⟩⟩, ⟨.polynomial 54, [6, 71], ⟨59, true, (132337/1000000)⟩⟩, ⟨.polynomial 55, [43, 45], ⟨29, true, (9161/62500)⟩⟩, ⟨.polynomial 57, [11, 62], ⟨234, true, (67701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 30, 97, 100, 33, 95, 35], ⟨146, true, (112039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 31, 98, 101, 21, 37, 53], ⟨467, true, (64151/500000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (64151/500000)⟩, ⟨146, true, (112039/500000)⟩, ⟨234, true, (67701/500000)⟩, ⟨29, true, (9161/62500)⟩, ⟨59, true, (132337/1000000)⟩, ⟨158, true, (69147/200000)⟩, ⟨149, true, (2057/6250)⟩, ⟨356, true, (178481/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 32, 99, 102, 53, 45, 28], ⟨167, true, (164851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [74, 8, 42, 102, 74], ⟨56, false, (196791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [75, 9, 43, 103, 18, 42], ⟨368, true, (32453/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 10, 44, 104, 37, 92, 86], ⟨468, true, (29033/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 1, 103, 105, 52, 19], ⟨56, true, (36997/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 2, 104, 106, 78, 45], ⟨356, false, (540789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [78, 3, 105, 107, 48, 94, 11], ⟨156, true, (230153/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [77, 91, 43, 29, 107, 13, 86], ⟨179, true, (36419/250000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (36419/250000)⟩, ⟨156, true, (230153/1000000)⟩, ⟨356, false, (540789/1000000)⟩, ⟨56, true, (36997/200000)⟩, ⟨468, true, (29033/250000)⟩, ⟨368, true, (32453/200000)⟩, ⟨56, false, (196791/500000)⟩, ⟨167, true, (164851/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 94, 102, 106, 17, 93, 0], ⟨679, true, (134597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [75, 34, 101, 107, 112, 55, 109], ⟨16, true, (7527/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [60, 9, 103, 104, 12, 100, 31], ⟨346, true, (92299/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [60, 2, 103, 104, 35, 24], ⟨236, true, (98747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 64, 43, 99, 101, 95, 49], ⟨478, true, (49549/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 91, 36, 100, 61, 8], ⟨57, true, (154653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 92, 37, 101, 60, 56, 4], ⟨17, true, (77773/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 93, 38, 102, 31, 83, 114], ⟨78, false, (456073/1000000)⟩⟩]
def state20 : List Endpoint := [⟨78, false, (456073/1000000)⟩, ⟨17, true, (77773/500000)⟩, ⟨57, true, (154653/1000000)⟩, ⟨478, true, (49549/500000)⟩, ⟨236, true, (98747/1000000)⟩, ⟨346, true, (92299/500000)⟩, ⟨16, true, (7527/62500)⟩, ⟨679, true, (134597/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [10, 94, 39, 103, 104, 9], ⟨157, true, (128187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 0, 98, 101, 34, 65, 63], ⟨37, true, (390611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 1, 99, 102, 44, 13, 8], ⟨67, true, (61749/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 2, 100, 103, 53, 34, 62], ⟨78, true, (49941/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [76, 3, 101, 104, 16, 64, 40], ⟨678, true, (167361/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [76, 13, 101, 102, 60, 31, 29], ⟨278, true, (222173/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [77, 14, 102, 103, 85, 55], ⟨279, false, (520871/1000000)⟩⟩, ⟨.polynomial 58, [4, 101], ⟨35, true, (180837/250000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (180837/250000)⟩, ⟨279, false, (520871/1000000)⟩, ⟨278, true, (222173/1000000)⟩, ⟨678, true, (167361/1000000)⟩, ⟨78, true, (49941/250000)⟩, ⟨67, true, (61749/500000)⟩, ⟨37, true, (390611/1000000)⟩, ⟨157, true, (128187/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨35, true, (180837/250000)⟩, ⟨279, false, (520871/1000000)⟩, ⟨278, true, (222173/1000000)⟩, ⟨678, true, (167361/1000000)⟩, ⟨78, true, (49941/250000)⟩, ⟨67, true, (61749/500000)⟩, ⟨37, true, (390611/1000000)⟩, ⟨157, true, (128187/1000000)⟩, ⟨78, false, (456073/1000000)⟩, ⟨17, true, (77773/500000)⟩, ⟨57, true, (154653/1000000)⟩, ⟨478, true, (49549/500000)⟩, ⟨236, true, (98747/1000000)⟩, ⟨346, true, (92299/500000)⟩, ⟨16, true, (7527/62500)⟩, ⟨679, true, (134597/1000000)⟩, ⟨179, true, (36419/250000)⟩, ⟨156, true, (230153/1000000)⟩, ⟨356, false, (540789/1000000)⟩, ⟨468, true, (29033/250000)⟩, ⟨368, true, (32453/200000)⟩, ⟨56, false, (196791/500000)⟩, ⟨167, true, (164851/1000000)⟩, ⟨467, true, (64151/500000)⟩, ⟨146, true, (112039/500000)⟩, ⟨234, true, (67701/500000)⟩, ⟨29, true, (9161/62500)⟩, ⟨59, true, (132337/1000000)⟩, ⟨356, true, (178481/500000)⟩, ⟨259, true, (363841/1000000)⟩, ⟨245, true, (41341/100000)⟩, ⟨235, true, (415967/1000000)⟩, ⟨28, true, (300211/1000000)⟩, ⟨347, true, (74999/500000)⟩, ⟨47, true, (16873/125000)⟩, ⟨237, true, (229967/1000000)⟩, ⟨369, true, (70179/500000)⟩, ⟨15, true, (132049/1000000)⟩, ⟨127, false, (628331/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨135, false, (105443/125000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨345, true, (19557/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 35, 36, 38, 42, 45, 46, 48, 49, 66, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [74, 23], ⟨249, true, (91019/125000)⟩⟩, ⟨.polynomial 60, [83, 6, 75], ⟨27, true, (154749/500000)⟩⟩, ⟨.polynomial 61, [83, 16, 69], ⟨13, true, (4788/15625)⟩⟩, ⟨.polynomial 62, [84, 82, 23], ⟨38, true, (69653/200000)⟩⟩, ⟨.polynomial 63, [14, 8, 63], ⟨58, true, (447417/1000000)⟩⟩, ⟨.polynomial 82, [17, 78, 41], ⟨239, true, (66421/200000)⟩⟩, ⟨.polynomial 64, [83, 81, 23], ⟨125, true, (416153/1000000)⟩⟩, ⟨.polynomial 65, [83, 9, 66], ⟨258, true, (408173/1000000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (408173/1000000)⟩, ⟨125, true, (416153/1000000)⟩, ⟨239, true, (66421/200000)⟩, ⟨58, true, (447417/1000000)⟩, ⟨38, true, (69653/200000)⟩, ⟨13, true, (4788/15625)⟩, ⟨27, true, (154749/500000)⟩, ⟨249, true, (91019/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [83, 82, 30], ⟨127, true, (350851/1000000)⟩⟩, ⟨.polynomial 68, [83, 82, 24], ⟨279, true, (320597/1000000)⟩⟩, ⟨.polynomial 71, [75, 72, 17], ⟨145, true, (314187/1000000)⟩⟩, ⟨.polynomial 72, [73, 72, 27], ⟨149, true, (82919/250000)⟩⟩, ⟨.polynomial 73, [72, 71, 15], ⟨568, true, (353361/1000000)⟩⟩, ⟨.polynomial 0, [10, 8, 9, 50, 68], ⟨18, true, (217049/1000000)⟩⟩, ⟨.polynomial 1, [14, 94, 11, 41, 67], ⟨15, true, (138309/1000000)⟩⟩, ⟨.polynomial 2, [15, 94, 96, 10, 69], ⟨56, true, (192427/1000000)⟩⟩]
def state23 : List Endpoint := [⟨56, true, (192427/1000000)⟩, ⟨15, true, (138309/1000000)⟩, ⟨18, true, (217049/1000000)⟩, ⟨568, true, (353361/1000000)⟩, ⟨149, true, (82919/250000)⟩, ⟨145, true, (314187/1000000)⟩, ⟨279, true, (320597/1000000)⟩, ⟨127, true, (350851/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 83, [51, 89, 10, 90, 17], ⟨236, true, (25089/250000)⟩⟩, ⟨.polynomial 4, [17, 87, 13, 89, 73], ⟨358, true, (16089/100000)⟩⟩, ⟨.polynomial 74, [43, 82, 48, 88, 63], ⟨248, true, (53271/500000)⟩⟩, ⟨.polynomial 7, [97, 80, 18, 81, 58], ⟨247, true, (114387/500000)⟩⟩, ⟨.polynomial 8, [91, 84, 90, 9, 65], ⟨148, true, (148973/1000000)⟩⟩, ⟨.polynomial 10, [21, 81, 5, 89, 39], ⟨57, true, (78743/500000)⟩⟩, ⟨.polynomial 12, [19, 10, 102, 93, 63], ⟨14, true, (225699/1000000)⟩⟩, ⟨.polynomial 84, [104, 10, 102, 51, 44], ⟨368, true, (167843/1000000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (167843/1000000)⟩, ⟨14, true, (225699/1000000)⟩, ⟨57, true, (78743/500000)⟩, ⟨148, true, (148973/1000000)⟩, ⟨247, true, (114387/500000)⟩, ⟨248, true, (53271/500000)⟩, ⟨358, true, (16089/100000)⟩, ⟨236, true, (25089/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [20, 88, 19, 94, 66], ⟨48, true, (16087/100000)⟩⟩, ⟨.polynomial 14, [51, 13, 105, 24, 77], ⟨129, true, (146743/1000000)⟩⟩, ⟨.polynomial 75, [103, 22, 13, 110, 18, 107, 81], ⟨268, true, (61177/500000)⟩⟩, ⟨.polynomial 18, [91, 33, 9, 61, 97, 5, 35], ⟨345, true, (159383/1000000)⟩⟩, ⟨.polynomial 76, [16, 60, 2, 3, 27, 14, 76], ⟨89, true, (40839/125000)⟩⟩, ⟨.polynomial 77, [106, 0, 102, 24, 58, 108, 86], ⟨569, true, (48891/250000)⟩⟩, ⟨.polynomial 19, [104, 1, 20, 109, 103, 34, 87], ⟨679, true, (145573/1000000)⟩⟩, ⟨.polynomial 22, [93, 23, 42, 24, 10, 107, 80], ⟨178, true, (134861/1000000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (134861/1000000)⟩, ⟨679, true, (145573/1000000)⟩, ⟨569, true, (48891/250000)⟩, ⟨89, true, (40839/125000)⟩, ⟨345, true, (159383/1000000)⟩, ⟨268, true, (61177/500000)⟩, ⟨129, true, (146743/1000000)⟩, ⟨48, true, (16087/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [94, 61, 93, 25, 20, 108, 81], ⟨179, true, (149833/1000000)⟩⟩, ⟨.polynomial 24, [52, 59, 112, 32, 8, 106, 79], ⟨46, true, (57347/500000)⟩⟩, ⟨.polynomial 27, [22, 17, 8, 47, 33, 101, 82], ⟨369, true, (148811/1000000)⟩⟩, ⟨.polynomial 28, [66, 97, 103, 113, 111, 106, 75], ⟨237, true, (233353/1000000)⟩⟩, ⟨.polynomial 29, [64, 98, 96, 107, 104, 60, 76], ⟨367, true, (175899/1000000)⟩⟩, ⟨.polynomial 31, [37, 99, 22, 70, 34, 102, 80], ⟨47, true, (69063/500000)⟩⟩, ⟨.polynomial 78, [38, 49, 20, 0, 34, 103, 89], ⟨347, true, (78009/500000)⟩⟩, ⟨.polynomial 34, [108, 118, 24, 15, 36, 26, 94], ⟨168, true, (21269/100000)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (21269/100000)⟩, ⟨347, true, (78009/500000)⟩, ⟨47, true, (69063/500000)⟩, ⟨367, true, (175899/1000000)⟩, ⟨237, true, (233353/1000000)⟩, ⟨369, true, (148811/1000000)⟩, ⟨46, true, (57347/500000)⟩, ⟨179, true, (149833/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨168, true, (21269/100000)⟩, ⟨347, true, (78009/500000)⟩, ⟨47, true, (69063/500000)⟩, ⟨367, true, (175899/1000000)⟩, ⟨237, true, (233353/1000000)⟩, ⟨369, true, (148811/1000000)⟩, ⟨46, true, (57347/500000)⟩, ⟨179, true, (149833/1000000)⟩, ⟨178, true, (134861/1000000)⟩, ⟨679, true, (145573/1000000)⟩, ⟨569, true, (48891/250000)⟩, ⟨345, true, (159383/1000000)⟩, ⟨268, true, (61177/500000)⟩, ⟨129, true, (146743/1000000)⟩, ⟨48, true, (16087/100000)⟩, ⟨368, true, (167843/1000000)⟩, ⟨14, true, (225699/1000000)⟩, ⟨57, true, (78743/500000)⟩, ⟨148, true, (148973/1000000)⟩, ⟨247, true, (114387/500000)⟩, ⟨248, true, (53271/500000)⟩, ⟨358, true, (16089/100000)⟩, ⟨236, true, (25089/250000)⟩, ⟨56, true, (192427/1000000)⟩, ⟨15, true, (138309/1000000)⟩, ⟨18, true, (217049/1000000)⟩, ⟨568, true, (353361/1000000)⟩, ⟨149, true, (82919/250000)⟩, ⟨127, true, (350851/1000000)⟩, ⟨13, true, (4788/15625)⟩, ⟨27, true, (154749/500000)⟩, ⟨249, true, (91019/125000)⟩, ⟨35, true, (180837/250000)⟩, ⟨279, false, (520871/1000000)⟩, ⟨78, true, (49941/250000)⟩, ⟨67, true, (61749/500000)⟩, ⟨157, true, (128187/1000000)⟩, ⟨17, true, (77773/500000)⟩, ⟨478, true, (49549/500000)⟩, ⟨468, true, (29033/250000)⟩, ⟨127, false, (628331/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 37, 38, 39, 40, 41, 44, 45, 47, 49, 51, 59, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [27, 12, 13, 39, 31, 0, 49], ⟨689, true, (49373/200000)⟩⟩, ⟨.polynomial 79, [83, 80, 13], ⟨28, true, (154177/500000)⟩⟩, ⟨.polynomial 85, [83, 37, 5], ⟨37, true, (392397/1000000)⟩⟩, ⟨.polynomial 38, [84, 82, 18], ⟨38, true, (353843/1000000)⟩⟩, ⟨.polynomial 39, [21, 38, 64], ⟨58, true, (1801/4000)⟩⟩, ⟨.polynomial 40, [9, 81, 74], ⟨235, true, (419353/1000000)⟩⟩, ⟨.polynomial 81, [28, 79, 11], ⟨239, true, (342167/1000000)⟩⟩, ⟨.polynomial 41, [26, 83, 73], ⟨245, true, (207387/500000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (207387/500000)⟩, ⟨239, true, (342167/1000000)⟩, ⟨235, true, (419353/1000000)⟩, ⟨58, true, (1801/4000)⟩, ⟨38, true, (353843/1000000)⟩, ⟨37, true, (392397/1000000)⟩, ⟨28, true, (154177/500000)⟩, ⟨689, true, (49373/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [85, 81, 18], ⟨259, true, (95391/250000)⟩⟩, ⟨.polynomial 46, [84, 21, 9], ⟨128, true, (107011/250000)⟩⟩, ⟨.polynomial 47, [84, 83, 19], ⟨279, true, (331573/1000000)⟩⟩, ⟨.polynomial 48, [23, 84, 10], ⟨289, true, (462219/1000000)⟩⟩, ⟨.polynomial 50, [81, 15, 73], ⟨356, true, (361899/1000000)⟩⟩, ⟨.polynomial 51, [76, 75, 20], ⟨149, true, (335833/1000000)⟩⟩, ⟨.polynomial 52, [50, 74, 22], ⟨158, true, (22253/62500)⟩⟩, ⟨.polynomial 54, [6, 74], ⟨59, true, (4337/31250)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (4337/31250)⟩, ⟨158, true, (22253/62500)⟩, ⟨149, true, (335833/1000000)⟩, ⟨356, true, (361899/1000000)⟩, ⟨289, true, (462219/1000000)⟩, ⟨279, true, (331573/1000000)⟩, ⟨128, true, (107011/250000)⟩, ⟨259, true, (95391/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [46, 49], ⟨29, true, (151913/1000000)⟩⟩, ⟨.polynomial 57, [11, 67], ⟨234, true, (17063/125000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (840617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 31, 98, 101, 35, 97, 37], ⟨146, true, (227141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 32, 99, 102, 22, 39, 58], ⟨467, true, (130207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 33, 100, 103, 58, 49, 29], ⟨167, true, (11041/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [78, 9, 45, 103, 78], ⟨56, false, (77729/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [79, 10, 46, 104, 19, 44], ⟨368, true, (21193/125000)⟩⟩]
def state29 : List Endpoint := [⟨368, true, (21193/125000)⟩, ⟨56, false, (77729/200000)⟩, ⟨167, true, (11041/62500)⟩, ⟨467, true, (130207/1000000)⟩, ⟨146, true, (227141/1000000)⟩, ⟨135, false, (840617/1000000)⟩, ⟨234, true, (17063/125000)⟩, ⟨29, true, (151913/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 11, 47, 105, 38, 95, 89], ⟨468, true, (122117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 94, 42, 22, 39, 96, 90], ⟨478, true, (50241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 2, 105, 107, 58, 21], ⟨56, true, (192893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 3, 106, 108, 83, 48], ⟨356, false, (539809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 4, 107, 109, 52, 98, 13], ⟨156, true, (236051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 34, 102, 51, 112, 58, 109], ⟨16, true, (24169/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [70, 8, 104, 105, 12, 102, 31], ⟨346, true, (37253/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [64, 40, 104, 105, 35, 24], ⟨236, true, (102757/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (102757/1000000)⟩, ⟨346, true, (37253/200000)⟩, ⟨16, true, (24169/200000)⟩, ⟨156, true, (236051/1000000)⟩, ⟨356, false, (539809/1000000)⟩, ⟨56, true, (192893/1000000)⟩, ⟨478, true, (50241/500000)⟩, ⟨468, true, (122117/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 93, 35, 101, 64, 5], ⟨57, true, (39463/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 94, 36, 102, 62, 57, 3], ⟨17, true, (158509/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 95, 37, 103, 30, 86, 113], ⟨78, false, (226789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 96, 38, 104, 105, 6], ⟨157, true, (32359/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [78, 0, 99, 102, 42, 9, 6], ⟨67, true, (1613/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 1, 100, 103, 51, 32, 62], ⟨78, true, (219641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [80, 2, 101, 104, 13, 64, 38], ⟨678, true, (3537/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [80, 46, 101, 102, 59, 29, 27], ⟨278, true, (58097/250000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (58097/250000)⟩, ⟨678, true, (3537/20000)⟩, ⟨78, true, (219641/1000000)⟩, ⟨67, true, (1613/12500)⟩, ⟨157, true, (32359/250000)⟩, ⟨78, false, (226789/500000)⟩, ⟨17, true, (158509/1000000)⟩, ⟨57, true, (39463/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨278, true, (58097/250000)⟩, ⟨678, true, (3537/20000)⟩, ⟨78, true, (219641/1000000)⟩, ⟨67, true, (1613/12500)⟩, ⟨157, true, (32359/250000)⟩, ⟨78, false, (226789/500000)⟩, ⟨17, true, (158509/1000000)⟩, ⟨57, true, (39463/250000)⟩, ⟨236, true, (102757/1000000)⟩, ⟨346, true, (37253/200000)⟩, ⟨16, true, (24169/200000)⟩, ⟨156, true, (236051/1000000)⟩, ⟨356, false, (539809/1000000)⟩, ⟨478, true, (50241/500000)⟩, ⟨468, true, (122117/1000000)⟩, ⟨368, true, (21193/125000)⟩, ⟨56, false, (77729/200000)⟩, ⟨167, true, (11041/62500)⟩, ⟨467, true, (130207/1000000)⟩, ⟨146, true, (227141/1000000)⟩, ⟨135, false, (840617/1000000)⟩, ⟨234, true, (17063/125000)⟩, ⟨29, true, (151913/1000000)⟩, ⟨59, true, (4337/31250)⟩, ⟨149, true, (335833/1000000)⟩, ⟨356, true, (361899/1000000)⟩, ⟨279, true, (331573/1000000)⟩, ⟨259, true, (95391/250000)⟩, ⟨245, true, (207387/500000)⟩, ⟨235, true, (419353/1000000)⟩, ⟨28, true, (154177/500000)⟩, ⟨347, true, (78009/500000)⟩, ⟨47, true, (69063/500000)⟩, ⟨367, true, (175899/1000000)⟩, ⟨237, true, (233353/1000000)⟩, ⟨369, true, (148811/1000000)⟩, ⟨46, true, (57347/500000)⟩, ⟨179, true, (149833/1000000)⟩, ⟨345, true, (159383/1000000)⟩, ⟨129, true, (146743/1000000)⟩, ⟨15, true, (138309/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 32, 34, 38, 41, 42, 43, 44, 45, 46, 47, 51, 53, 64, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [41, 37, 62, 63, 48, 39], ⟨279, false, (259459/500000)⟩⟩, ⟨.polynomial 58, [4, 62], ⟨35, true, (72889/100000)⟩⟩, ⟨.polynomial 59, [76, 20], ⟨249, true, (730057/1000000)⟩⟩, ⟨.polynomial 60, [85, 6, 77], ⟨27, true, (1969/6250)⟩⟩, ⟨.polynomial 87, [85, 40, 13], ⟨34, true, (393959/1000000)⟩⟩, ⟨.polynomial 61, [86, 15, 73], ⟨13, true, (61369/200000)⟩⟩, ⟨.polynomial 88, [87, 9, 39], ⟨37, true, (397939/1000000)⟩⟩, ⟨.polynomial 62, [88, 86, 22], ⟨38, true, (44443/125000)⟩⟩]
def state32 : List Endpoint := [⟨38, true, (44443/125000)⟩, ⟨37, true, (397939/1000000)⟩, ⟨13, true, (61369/200000)⟩, ⟨34, true, (393959/1000000)⟩, ⟨27, true, (1969/6250)⟩, ⟨249, true, (730057/1000000)⟩, ⟨35, true, (72889/100000)⟩, ⟨279, false, (259459/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [15, 10, 68], ⟨58, true, (470493/1000000)⟩⟩, ⟨.polynomial 82, [17, 82, 44], ⟨239, true, (43071/125000)⟩⟩, ⟨.polynomial 64, [87, 85, 21], ⟨125, true, (422051/1000000)⟩⟩, ⟨.polynomial 65, [87, 11, 71], ⟨258, true, (104597/250000)⟩⟩, ⟨.polynomial 67, [87, 86, 29], ⟨127, true, (11333/31250)⟩⟩, ⟨.polynomial 71, [79, 76, 17], ⟨145, true, (78859/250000)⟩⟩, ⟨.polynomial 73, [75, 74, 15], ⟨568, true, (7257/20000)⟩⟩, ⟨.polynomial 0, [9, 6, 7, 55, 71], ⟨18, true, (717/3125)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (717/3125)⟩, ⟨568, true, (7257/20000)⟩, ⟨145, true, (78859/250000)⟩, ⟨127, true, (11333/31250)⟩, ⟨258, true, (104597/250000)⟩, ⟨125, true, (422051/1000000)⟩, ⟨239, true, (43071/125000)⟩, ⟨58, true, (470493/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [14, 96, 10, 39, 70], ⟨15, true, (70789/500000)⟩⟩, ⟨.polynomial 2, [15, 96, 98, 8, 72], ⟨56, true, (197131/1000000)⟩⟩, ⟨.polynomial 83, [52, 91, 8, 92, 17], ⟨236, true, (51787/500000)⟩⟩, ⟨.polynomial 4, [17, 90, 11, 57, 76], ⟨358, true, (164451/1000000)⟩⟩, ⟨.polynomial 74, [41, 85, 48, 91, 66], ⟨248, true, (107021/1000000)⟩⟩, ⟨.polynomial 6, [0, 85, 18, 86, 71], ⟨489, true, (112823/1000000)⟩⟩, ⟨.polynomial 7, [100, 84, 19, 85, 63], ⟨247, true, (28641/125000)⟩⟩, ⟨.polynomial 8, [95, 88, 94, 9, 69], ⟨148, true, (29843/200000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (29843/200000)⟩, ⟨247, true, (28641/125000)⟩, ⟨489, true, (112823/1000000)⟩, ⟨248, true, (107021/1000000)⟩, ⟨358, true, (164451/1000000)⟩, ⟨236, true, (51787/500000)⟩, ⟨56, true, (197131/1000000)⟩, ⟨15, true, (70789/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [22, 85, 6, 93, 36], ⟨57, true, (159537/1000000)⟩⟩, ⟨.polynomial 12, [19, 49, 105, 97, 68], ⟨14, true, (56979/250000)⟩⟩, ⟨.polynomial 84, [107, 11, 105, 51, 42], ⟨368, true, (173427/1000000)⟩⟩, ⟨.polynomial 13, [19, 92, 18, 98, 71], ⟨48, true, (5219/31250)⟩⟩, ⟨.polynomial 14, [50, 52, 108, 25, 81], ⟨129, true, (37499/250000)⟩⟩, ⟨.polynomial 75, [106, 21, 14, 113, 17, 110, 85], ⟨268, true, (125329/1000000)⟩⟩, ⟨.polynomial 18, [95, 23, 10, 62, 101, 5, 35], ⟨345, true, (82191/500000)⟩⟩, ⟨.polynomial 76, [55, 61, 2, 3, 28, 15, 80], ⟨89, true, (172003/500000)⟩⟩]
def state35 : List Endpoint := [⟨89, true, (172003/500000)⟩, ⟨345, true, (82191/500000)⟩, ⟨268, true, (125329/1000000)⟩, ⟨129, true, (37499/250000)⟩, ⟨48, true, (5219/31250)⟩, ⟨368, true, (173427/1000000)⟩, ⟨14, true, (56979/250000)⟩, ⟨57, true, (159537/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [109, 0, 105, 23, 59, 111, 90], ⟨569, true, (51387/250000)⟩⟩, ⟨.polynomial 19, [107, 1, 59, 112, 106, 35, 91], ⟨679, true, (153847/1000000)⟩⟩, ⟨.polynomial 20, [29, 111, 70, 63, 115, 62, 93], ⟨346, true, (189441/1000000)⟩⟩, ⟨.polynomial 22, [98, 23, 48, 24, 11, 111, 85], ⟨178, true, (34491/250000)⟩⟩, ⟨.polynomial 23, [99, 63, 98, 25, 60, 112, 86], ⟨179, true, (153577/1000000)⟩⟩, ⟨.polynomial 24, [51, 59, 116, 34, 9, 110, 84], ⟨46, true, (117313/1000000)⟩⟩, ⟨.polynomial 27, [62, 19, 9, 3, 35, 106, 87], ⟨369, true, (76149/500000)⟩⟩, ⟨.polynomial 28, [68, 102, 108, 117, 115, 111, 81], ⟨237, true, (233929/1000000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (233929/1000000)⟩, ⟨369, true, (76149/500000)⟩, ⟨46, true, (117313/1000000)⟩, ⟨179, true, (153577/1000000)⟩, ⟨178, true, (34491/250000)⟩, ⟨346, true, (189441/1000000)⟩, ⟨679, true, (153847/1000000)⟩, ⟨569, true, (51387/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨237, true, (233929/1000000)⟩, ⟨369, true, (76149/500000)⟩, ⟨46, true, (117313/1000000)⟩, ⟨179, true, (153577/1000000)⟩, ⟨178, true, (34491/250000)⟩, ⟨346, true, (189441/1000000)⟩, ⟨679, true, (153847/1000000)⟩, ⟨569, true, (51387/250000)⟩, ⟨345, true, (82191/500000)⟩, ⟨268, true, (125329/1000000)⟩, ⟨129, true, (37499/250000)⟩, ⟨48, true, (5219/31250)⟩, ⟨368, true, (173427/1000000)⟩, ⟨14, true, (56979/250000)⟩, ⟨57, true, (159537/1000000)⟩, ⟨148, true, (29843/200000)⟩, ⟨247, true, (28641/125000)⟩, ⟨489, true, (112823/1000000)⟩, ⟨248, true, (107021/1000000)⟩, ⟨358, true, (164451/1000000)⟩, ⟨236, true, (51787/500000)⟩, ⟨56, true, (197131/1000000)⟩, ⟨15, true, (70789/500000)⟩, ⟨18, true, (717/3125)⟩, ⟨568, true, (7257/20000)⟩, ⟨127, true, (11333/31250)⟩, ⟨38, true, (44443/125000)⟩, ⟨13, true, (61369/200000)⟩, ⟨27, true, (1969/6250)⟩, ⟨249, true, (730057/1000000)⟩, ⟨35, true, (72889/100000)⟩, ⟨279, false, (259459/500000)⟩, ⟨278, true, (58097/250000)⟩, ⟨78, true, (219641/1000000)⟩, ⟨67, true, (1613/12500)⟩, ⟨157, true, (32359/250000)⟩, ⟨17, true, (158509/1000000)⟩, ⟨478, true, (50241/500000)⟩, ⟨468, true, (122117/1000000)⟩, ⟨146, true, (227141/1000000)⟩, ⟨135, false, (840617/1000000)⟩, ⟨149, true, (335833/1000000)⟩, ⟨356, true, (361899/1000000)⟩, ⟨347, true, (78009/500000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 32, 34, 36, 37, 38, 39, 40, 42, 43, 44, 46, 53, 54, 59, 60, 64, 65, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [42, 66, 64, 75, 72, 39, 45], ⟨367, true, (177259/1000000)⟩⟩, ⟨.polynomial 31, [31, 67, 23, 44, 28, 70, 41], ⟨47, true, (140863/1000000)⟩⟩, ⟨.polynomial 78, [32, 39, 21, 0, 28, 71, 57], ⟨347, true, (159943/1000000)⟩⟩, ⟨.polynomial 34, [76, 85, 25, 15, 30, 27, 62], ⟨168, true, (108951/500000)⟩⟩, ⟨.polynomial 35, [45, 13, 14, 42, 33, 0, 56], ⟨689, true, (25499/100000)⟩⟩, ⟨.polynomial 80, [89, 7, 10], ⟨34, true, (199877/500000)⟩⟩, ⟨.polynomial 85, [90, 40, 5], ⟨37, true, (399299/1000000)⟩⟩, ⟨.polynomial 38, [91, 89, 19], ⟨38, true, (359427/1000000)⟩⟩]
def state37 : List Endpoint := [⟨38, true, (359427/1000000)⟩, ⟨37, true, (399299/1000000)⟩, ⟨34, true, (199877/500000)⟩, ⟨689, true, (25499/100000)⟩, ⟨168, true, (108951/500000)⟩, ⟨347, true, (159943/1000000)⟩, ⟨47, true, (140863/1000000)⟩, ⟨367, true, (177259/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [22, 41, 71], ⟨58, true, (236089/500000)⟩⟩, ⟨.polynomial 40, [9, 88, 81], ⟨235, true, (419929/1000000)⟩⟩, ⟨.polynomial 81, [30, 86, 11], ⟨239, true, (43609/125000)⟩⟩, ⟨.polynomial 41, [27, 90, 80], ⟨245, true, (51891/125000)⟩⟩, ⟨.polynomial 44, [92, 88, 19], ⟨259, true, (97887/250000)⟩⟩, ⟨.polynomial 46, [91, 22, 9], ⟨128, true, (436231/1000000)⟩⟩, ⟨.polynomial 47, [91, 90, 20], ⟨279, true, (339847/1000000)⟩⟩, ⟨.polynomial 48, [24, 91, 10], ⟨289, true, (473319/1000000)⟩⟩]
def state38 : List Endpoint := [⟨289, true, (473319/1000000)⟩, ⟨279, true, (339847/1000000)⟩, ⟨128, true, (436231/1000000)⟩, ⟨259, true, (97887/250000)⟩, ⟨245, true, (51891/125000)⟩, ⟨239, true, (43609/125000)⟩, ⟨235, true, (419929/1000000)⟩, ⟨58, true, (236089/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 50, [88, 15, 80], ⟨356, true, (363259/1000000)⟩⟩, ⟨.polynomial 51, [83, 82, 20], ⟨149, true, (339577/1000000)⟩⟩, ⟨.polynomial 52, [53, 81, 22], ⟨158, true, (901/2500)⟩⟩, ⟨.polynomial 54, [6, 81], ⟨59, true, (28483/200000)⟩⟩, ⟨.polynomial 55, [48, 51], ⟨29, true, (31047/200000)⟩⟩, ⟨.polynomial 57, [11, 74], ⟨234, true, (34173/250000)⟩⟩, ⟨.polynomial 86, [30], ⟨135, false, (417809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 32, 105, 108, 36, 104, 38], ⟨146, true, (228221/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (228221/1000000)⟩, ⟨135, false, (417809/500000)⟩, ⟨234, true, (34173/250000)⟩, ⟨29, true, (31047/200000)⟩, ⟨59, true, (28483/200000)⟩, ⟨158, true, (901/2500)⟩, ⟨149, true, (339577/1000000)⟩, ⟨356, true, (363259/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 33, 106, 109, 22, 40, 61], ⟨467, true, (65971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 34, 107, 110, 61, 50, 29], ⟨167, true, (22667/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [85, 9, 47, 110, 85], ⟨56, false, (77457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [86, 10, 48, 111, 21, 35], ⟨346, true, (19027/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [87, 11, 49, 112, 39, 102, 96], ⟨468, true, (12487/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 101, 43, 22, 40, 103, 97], ⟨478, true, (101159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 42, 112, 114, 60, 21], ⟨56, true, (6169/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 43, 113, 115, 90, 50], ⟨356, false, (67403/125000)⟩⟩]
def state40 : List Endpoint := [⟨356, false, (67403/125000)⟩, ⟨56, true, (6169/31250)⟩, ⟨478, true, (101159/1000000)⟩, ⟨468, true, (12487/100000)⟩, ⟨346, true, (19027/100000)⟩, ⟨56, false, (77457/200000)⟩, ⟨167, true, (22667/125000)⟩, ⟨467, true, (65971/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 44, 114, 116, 54, 105, 13], ⟨156, true, (2987/12500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [87, 34, 109, 53, 119, 60, 116], ⟨16, true, (120899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [85, 99, 19, 50, 85], ⟨247, false, (27277/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [66, 41, 111, 112, 35, 24], ⟨236, true, (104449/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [67, 42, 112, 113, 68, 20], ⟨268, true, (31619/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [68, 43, 113, 114, 2, 102], ⟨467, false, (263331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 102, 37, 110, 68, 7], ⟨57, true, (79879/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [7, 103, 38, 111, 66, 61, 5], ⟨17, true, (79883/500000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (79883/500000)⟩, ⟨57, true, (79879/500000)⟩, ⟨467, false, (263331/1000000)⟩, ⟨268, true, (31619/250000)⟩, ⟨236, true, (104449/1000000)⟩, ⟨247, false, (27277/62500)⟩, ⟨16, true, (120899/1000000)⟩, ⟨156, true, (2987/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨17, true, (79883/500000)⟩, ⟨57, true, (79879/500000)⟩, ⟨467, false, (263331/1000000)⟩, ⟨268, true, (31619/250000)⟩, ⟨236, true, (104449/1000000)⟩, ⟨16, true, (120899/1000000)⟩, ⟨156, true, (2987/12500)⟩, ⟨356, false, (67403/125000)⟩, ⟨56, true, (6169/31250)⟩, ⟨478, true, (101159/1000000)⟩, ⟨468, true, (12487/100000)⟩, ⟨346, true, (19027/100000)⟩, ⟨56, false, (77457/200000)⟩, ⟨167, true, (22667/125000)⟩, ⟨467, true, (65971/500000)⟩, ⟨146, true, (228221/1000000)⟩, ⟨135, false, (417809/500000)⟩, ⟨234, true, (34173/250000)⟩, ⟨29, true, (31047/200000)⟩, ⟨59, true, (28483/200000)⟩, ⟨149, true, (339577/1000000)⟩, ⟨356, true, (363259/1000000)⟩, ⟨289, true, (473319/1000000)⟩, ⟨279, true, (339847/1000000)⟩, ⟨128, true, (436231/1000000)⟩, ⟨259, true, (97887/250000)⟩, ⟨245, true, (51891/125000)⟩, ⟨235, true, (419929/1000000)⟩, ⟨58, true, (236089/500000)⟩, ⟨38, true, (359427/1000000)⟩, ⟨689, true, (25499/100000)⟩, ⟨168, true, (108951/500000)⟩, ⟨347, true, (159943/1000000)⟩, ⟨47, true, (140863/1000000)⟩, ⟨367, true, (177259/1000000)⟩, ⟨237, true, (233929/1000000)⟩, ⟨369, true, (76149/500000)⟩, ⟨46, true, (117313/1000000)⟩, ⟨179, true, (153577/1000000)⟩, ⟨345, true, (82191/500000)⟩, ⟨129, true, (37499/250000)⟩, ⟨48, true, (5219/31250)⟩, ⟨489, true, (112823/1000000)⟩, ⟨248, true, (107021/1000000)⟩, ⟨15, true, (70789/500000)⟩, ⟨18, true, (717/3125)⟩, ⟨568, true, (7257/20000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 48, 50, 51, 57, 58, 62, 63, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [7, 67, 34, 75, 87, 12], ⟨67, false, (29707/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [8, 68, 35, 76, 30, 59, 86], ⟨78, false, (452229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 69, 36, 77, 78, 8], ⟨157, true, (65039/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 0, 72, 75, 40, 11, 8], ⟨67, true, (26309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 1, 73, 76, 45, 32, 49], ⟨78, true, (28691/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 2, 74, 77, 15, 51, 36], ⟨678, true, (181167/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [53, 44, 74, 75, 49, 30, 28], ⟨278, true, (236273/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [54, 45, 75, 76, 61, 47], ⟨279, false, (518313/1000000)⟩⟩]
def state42 : List Endpoint := [⟨279, false, (518313/1000000)⟩, ⟨278, true, (236273/1000000)⟩, ⟨678, true, (181167/1000000)⟩, ⟨78, true, (28691/125000)⟩, ⟨67, true, (26309/200000)⟩, ⟨157, true, (65039/500000)⟩, ⟨78, false, (452229/1000000)⟩, ⟨67, false, (29707/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [4, 75], ⟨35, true, (146279/200000)⟩⟩, ⟨.polynomial 59, [89, 23], ⟨249, true, (45737/62500)⟩⟩, ⟨.polynomial 60, [98, 6, 90], ⟨27, true, (63509/200000)⟩⟩, ⟨.polynomial 89, [99, 96, 14], ⟨28, true, (78119/250000)⟩⟩, ⟨.polynomial 87, [99, 49, 23], ⟨34, true, (400583/1000000)⟩⟩, ⟨.polynomial 61, [100, 18, 87], ⟨13, true, (306899/1000000)⟩⟩, ⟨.polynomial 88, [101, 10, 48], ⟨37, true, (100451/250000)⟩⟩, ⟨.polynomial 63, [16, 10, 81], ⟨58, true, (241143/500000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (241143/500000)⟩, ⟨37, true, (100451/250000)⟩, ⟨13, true, (306899/1000000)⟩, ⟨34, true, (400583/1000000)⟩, ⟨28, true, (78119/250000)⟩, ⟨27, true, (63509/200000)⟩, ⟨249, true, (45737/62500)⟩, ⟨35, true, (146279/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 82, [20, 95, 52], ⟨239, true, (349747/1000000)⟩⟩, ⟨.polynomial 64, [100, 98, 23], ⟨125, true, (1328/3125)⟩⟩, ⟨.polynomial 65, [100, 11, 84], ⟨258, true, (422273/1000000)⟩⟩, ⟨.polynomial 67, [100, 99, 32], ⟨127, true, (45917/125000)⟩⟩, ⟨.polynomial 90, [23, 99, 50], ⟨289, true, (237233/500000)⟩⟩, ⟨.polynomial 71, [93, 90, 18], ⟨145, true, (158039/500000)⟩⟩, ⟨.polynomial 73, [89, 88, 16], ⟨568, true, (367167/1000000)⟩⟩, ⟨.polynomial 0, [9, 7, 52, 67, 85], ⟨18, true, (23579/100000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (23579/100000)⟩, ⟨568, true, (367167/1000000)⟩, ⟨145, true, (158039/500000)⟩, ⟨289, true, (237233/500000)⟩, ⟨127, true, (45917/125000)⟩, ⟨258, true, (422273/1000000)⟩, ⟨125, true, (1328/3125)⟩, ⟨239, true, (349747/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 1, [15, 110, 10, 43, 84], ⟨15, true, (35829/250000)⟩⟩, ⟨.polynomial 2, [16, 110, 112, 9, 86], ⟨56, true, (199481/1000000)⟩⟩, ⟨.polynomial 83, [61, 105, 9, 106, 18], ⟨236, true, (104727/1000000)⟩⟩, ⟨.polynomial 91, [107, 6, 106, 20, 19], ⟨268, true, (63763/500000)⟩⟩, ⟨.polynomial 4, [19, 105, 57, 67, 91], ⟨358, true, (3359/20000)⟩⟩, ⟨.polynomial 5, [46, 71, 19, 106, 80], ⟨248, true, (107213/1000000)⟩⟩, ⟨.polynomial 6, [0, 100, 20, 101, 86], ⟨489, true, (113083/1000000)⟩⟩, ⟨.polynomial 7, [115, 99, 21, 100, 78], ⟨247, true, (4589/20000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (4589/20000)⟩, ⟨489, true, (113083/1000000)⟩, ⟨248, true, (107213/1000000)⟩, ⟨358, true, (3359/20000)⟩, ⟨268, true, (63763/500000)⟩, ⟨236, true, (104727/1000000)⟩, ⟨56, true, (199481/1000000)⟩, ⟨15, true, (35829/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 8, [110, 103, 109, 10, 84], ⟨148, true, (7467/50000)⟩⟩, ⟨.polynomial 10, [24, 100, 7, 108, 40], ⟨57, true, (40137/250000)⟩⟩, ⟨.polynomial 12, [20, 54, 120, 112, 83], ⟨14, true, (57437/250000)⟩⟩, ⟨.polynomial 84, [122, 12, 120, 56, 47], ⟨368, true, (175399/1000000)⟩⟩, ⟨.polynomial 13, [65, 107, 20, 113, 86], ⟨48, true, (170177/1000000)⟩⟩, ⟨.polynomial 14, [55, 57, 123, 27, 96], ⟨129, true, (7617/50000)⟩⟩, ⟨.polynomial 16, [58, 126, 0, 75, 28, 43, 93], ⟨69, true, (80117/500000)⟩⟩, ⟨.polynomial 18, [110, 24, 10, 72, 116, 5, 37], ⟨345, true, (4199/25000)⟩⟩]
def state46 : List Endpoint := [⟨345, true, (4199/25000)⟩, ⟨69, true, (80117/500000)⟩, ⟨129, true, (7617/50000)⟩, ⟨48, true, (170177/1000000)⟩, ⟨368, true, (175399/1000000)⟩, ⟨14, true, (57437/250000)⟩, ⟨57, true, (40137/250000)⟩, ⟨148, true, (7467/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨345, true, (4199/25000)⟩, ⟨69, true, (80117/500000)⟩, ⟨129, true, (7617/50000)⟩, ⟨48, true, (170177/1000000)⟩, ⟨368, true, (175399/1000000)⟩, ⟨14, true, (57437/250000)⟩, ⟨57, true, (40137/250000)⟩, ⟨148, true, (7467/50000)⟩, ⟨247, true, (4589/20000)⟩, ⟨489, true, (113083/1000000)⟩, ⟨248, true, (107213/1000000)⟩, ⟨358, true, (3359/20000)⟩, ⟨268, true, (63763/500000)⟩, ⟨236, true, (104727/1000000)⟩, ⟨56, true, (199481/1000000)⟩, ⟨15, true, (35829/250000)⟩, ⟨18, true, (23579/100000)⟩, ⟨568, true, (367167/1000000)⟩, ⟨127, true, (45917/125000)⟩, ⟨258, true, (422273/1000000)⟩, ⟨125, true, (1328/3125)⟩, ⟨58, true, (241143/500000)⟩, ⟨13, true, (306899/1000000)⟩, ⟨34, true, (400583/1000000)⟩, ⟨28, true, (78119/250000)⟩, ⟨27, true, (63509/200000)⟩, ⟨249, true, (45737/62500)⟩, ⟨35, true, (146279/200000)⟩, ⟨279, false, (518313/1000000)⟩, ⟨278, true, (236273/1000000)⟩, ⟨78, true, (28691/125000)⟩, ⟨67, true, (26309/200000)⟩, ⟨157, true, (65039/500000)⟩, ⟨67, false, (29707/125000)⟩, ⟨17, true, (79883/500000)⟩, ⟨467, false, (263331/1000000)⟩, ⟨478, true, (101159/1000000)⟩, ⟨468, true, (12487/100000)⟩, ⟨146, true, (228221/1000000)⟩, ⟨135, false, (417809/500000)⟩, ⟨29, true, (31047/200000)⟩, ⟨149, true, (339577/1000000)⟩, ⟨356, true, (363259/1000000)⟩, ⟨279, true, (339847/1000000)⟩, ⟨259, true, (97887/250000)⟩, ⟨245, true, (51891/125000)⟩, ⟨235, true, (419929/1000000)⟩, ⟨38, true, (359427/1000000)⟩, ⟨347, true, (159943/1000000)⟩, ⟨46, true, (117313/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 42, 49, 50, 55, 56, 58, 60, 61, 63, 65, 66, 67, 69, 72, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 76, [41, 24, 2, 3, 26, 16, 58], ⟨89, true, (7077/20000)⟩⟩, ⟨.polynomial 77, [87, 0, 83, 22, 45, 89, 68], ⟨569, true, (105491/500000)⟩⟩, ⟨.polynomial 19, [85, 1, 45, 90, 84, 32, 69], ⟨679, true, (7933/50000)⟩⟩, ⟨.polynomial 20, [26, 89, 52, 49, 93, 48, 71], ⟨346, true, (192229/1000000)⟩⟩, ⟨.polynomial 22, [76, 23, 40, 24, 11, 89, 63], ⟨178, true, (27869/200000)⟩⟩, ⟨.polynomial 23, [77, 49, 76, 25, 46, 90, 64], ⟨179, true, (7791/50000)⟩⟩, ⟨.polynomial 24, [43, 46, 94, 32, 9, 88, 62], ⟨46, true, (29699/250000)⟩⟩, ⟨.polynomial 27, [48, 20, 9, 3, 33, 84, 65], ⟨369, true, (154401/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, true, (154401/1000000)⟩, ⟨46, true, (29699/250000)⟩, ⟨179, true, (7791/50000)⟩, ⟨178, true, (27869/200000)⟩, ⟨346, true, (192229/1000000)⟩, ⟨679, true, (7933/50000)⟩, ⟨569, true, (105491/500000)⟩, ⟨89, true, (7077/20000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 28, [54, 80, 86, 95, 93, 89, 59], ⟨237, true, (234027/1000000)⟩⟩, ⟨.polynomial 29, [51, 81, 79, 90, 87, 47, 60], ⟨367, true, (88837/500000)⟩⟩, ⟨.polynomial 31, [37, 82, 25, 58, 32, 85, 49], ⟨47, true, (35747/250000)⟩⟩, ⟨.polynomial 78, [38, 47, 22, 0, 58, 86, 72], ⟨347, true, (162361/1000000)⟩⟩, ⟨.polynomial 34, [91, 100, 27, 16, 34, 29, 77], ⟨168, true, (55047/250000)⟩⟩, ⟨.polynomial 35, [54, 25, 15, 50, 39, 0, 71], ⟨689, true, (64901/250000)⟩⟩, ⟨.polynomial 80, [104, 7, 10], ⟨34, true, (16161/40000)⟩⟩, ⟨.polynomial 85, [105, 46, 5], ⟨37, true, (402219/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (402219/1000000)⟩, ⟨34, true, (16161/40000)⟩, ⟨689, true, (64901/250000)⟩, ⟨168, true, (55047/250000)⟩, ⟨347, true, (162361/1000000)⟩, ⟨47, true, (35747/250000)⟩, ⟨367, true, (88837/500000)⟩, ⟨237, true, (234027/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 38, [106, 104, 20], ⟨38, true, (361399/1000000)⟩⟩, ⟨.polynomial 92, [107, 18, 9], ⟨39, true, (81527/200000)⟩⟩, ⟨.polynomial 39, [24, 48, 87], ⟨58, true, (120769/250000)⟩⟩, ⟨.polynomial 40, [10, 104, 97], ⟨235, true, (420027/1000000)⟩⟩, ⟨.polynomial 81, [33, 102, 12], ⟨239, true, (5502/15625)⟩⟩, ⟨.polynomial 41, [29, 106, 96], ⟨245, true, (8309/20000)⟩⟩, ⟨.polynomial 44, [108, 104, 20], ⟨259, true, (198491/500000)⟩⟩, ⟨.polynomial 46, [107, 35, 10], ⟨128, true, (220357/500000)⟩⟩]
def state49 : List Endpoint := [⟨128, true, (220357/500000)⟩, ⟨259, true, (198491/500000)⟩, ⟨245, true, (8309/20000)⟩, ⟨239, true, (5502/15625)⟩, ⟨235, true, (420027/1000000)⟩, ⟨58, true, (120769/250000)⟩, ⟨39, true, (81527/200000)⟩, ⟨38, true, (361399/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [107, 106, 21], ⟨279, true, (17233/50000)⟩⟩, ⟨.polynomial 48, [37, 107, 11], ⟨289, true, (48013/100000)⟩⟩, ⟨.polynomial 50, [104, 16, 96], ⟨356, true, (181837/500000)⟩⟩, ⟨.polynomial 51, [99, 98, 21], ⟨149, true, (17091/50000)⟩⟩, ⟨.polynomial 52, [60, 97, 23], ⟨158, true, (362423/1000000)⟩⟩, ⟨.polynomial 54, [6, 97], ⟨59, true, (18049/125000)⟩⟩, ⟨.polynomial 55, [55, 58], ⟨29, true, (156657/1000000)⟩⟩, ⟨.polynomial 93, [66, 64], ⟨47, false, (343019/1000000)⟩⟩]
def state50 : List Endpoint := [⟨47, false, (343019/1000000)⟩, ⟨29, true, (156657/1000000)⟩, ⟨59, true, (18049/125000)⟩, ⟨158, true, (362423/1000000)⟩, ⟨149, true, (17091/50000)⟩, ⟨356, true, (181837/500000)⟩, ⟨289, true, (48013/100000)⟩, ⟨279, true, (17233/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [12, 91], ⟨234, true, (34181/250000)⟩⟩, ⟨.polynomial 86, [33], ⟨135, false, (20801/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [101, 46, 122, 125, 39, 121, 41], ⟨146, true, (114523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [102, 47, 123, 126, 24, 43, 71], ⟨467, true, (133063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [103, 48, 124, 127, 70, 54, 31], ⟨167, true, (91669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [102, 10, 51, 127, 102], ⟨56, false, (38687/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [103, 11, 52, 128, 23, 38], ⟨346, true, (192703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [104, 12, 53, 129, 42, 119, 113], ⟨468, true, (126273/1000000)⟩⟩]
def state51 : List Endpoint := [⟨468, true, (126273/1000000)⟩, ⟨346, true, (192703/1000000)⟩, ⟨56, false, (38687/100000)⟩, ⟨167, true, (91669/500000)⟩, ⟨467, true, (133063/1000000)⟩, ⟨146, true, (114523/500000)⟩, ⟨135, false, (20801/25000)⟩, ⟨234, true, (34181/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨468, true, (126273/1000000)⟩, ⟨346, true, (192703/1000000)⟩, ⟨56, false, (38687/100000)⟩, ⟨167, true, (91669/500000)⟩, ⟨467, true, (133063/1000000)⟩, ⟨146, true, (114523/500000)⟩, ⟨135, false, (20801/25000)⟩, ⟨234, true, (34181/250000)⟩, ⟨47, false, (343019/1000000)⟩, ⟨29, true, (156657/1000000)⟩, ⟨59, true, (18049/125000)⟩, ⟨158, true, (362423/1000000)⟩, ⟨149, true, (17091/50000)⟩, ⟨356, true, (181837/500000)⟩, ⟨289, true, (48013/100000)⟩, ⟨279, true, (17233/50000)⟩, ⟨128, true, (220357/500000)⟩, ⟨259, true, (198491/500000)⟩, ⟨245, true, (8309/20000)⟩, ⟨239, true, (5502/15625)⟩, ⟨235, true, (420027/1000000)⟩, ⟨58, true, (120769/250000)⟩, ⟨39, true, (81527/200000)⟩, ⟨38, true, (361399/1000000)⟩, ⟨37, true, (402219/1000000)⟩, ⟨689, true, (64901/250000)⟩, ⟨168, true, (55047/250000)⟩, ⟨347, true, (162361/1000000)⟩, ⟨47, true, (35747/250000)⟩, ⟨367, true, (88837/500000)⟩, ⟨237, true, (234027/1000000)⟩, ⟨369, true, (154401/1000000)⟩, ⟨46, true, (29699/250000)⟩, ⟨179, true, (7791/50000)⟩, ⟨679, true, (7933/50000)⟩, ⟨345, true, (4199/25000)⟩, ⟨129, true, (7617/50000)⟩, ⟨48, true, (170177/1000000)⟩, ⟨368, true, (175399/1000000)⟩, ⟨57, true, (40137/250000)⟩, ⟨247, true, (4589/20000)⟩, ⟨489, true, (113083/1000000)⟩, ⟨248, true, (107213/1000000)⟩, ⟨358, true, (3359/20000)⟩, ⟨236, true, (104727/1000000)⟩, ⟨15, true, (35829/250000)⟩, ⟨18, true, (23579/100000)⟩, ⟨568, true, (367167/1000000)⟩, ⟨127, true, (45917/125000)⟩, ⟨13, true, (306899/1000000)⟩, ⟨35, true, (146279/200000)⟩, ⟨279, false, (518313/1000000)⟩, ⟨278, true, (236273/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 42, 43, 44, 46, 48, 49, 50, 51, 53, 55, 56, 57, 58, 62, 67, 68, 69, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 81, 39, 24, 37, 83, 77], ⟨478, true, (25377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [68, 39, 91, 93, 51, 22], ⟨56, true, (199611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 40, 92, 94, 70, 45], ⟨356, false, (538649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [70, 41, 93, 95, 48, 85, 14], ⟨156, true, (240459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 35, 89, 48, 98, 53, 95], ⟨16, true, (60453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [65, 79, 20, 45, 65], ⟨247, false, (431619/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [57, 40, 91, 92, 36, 25], ⟨236, true, (26293/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [58, 41, 92, 93, 55, 43], ⟨126, true, (23311/250000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (23311/250000)⟩, ⟨236, true, (26293/250000)⟩, ⟨247, false, (431619/1000000)⟩, ⟨16, true, (60453/500000)⟩, ⟨156, true, (240459/1000000)⟩, ⟨356, false, (538649/1000000)⟩, ⟨56, true, (199611/1000000)⟩, ⟨478, true, (25377/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [59, 42, 93, 94, 60, 22], ⟨268, true, (64271/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [60, 43, 94, 95, 3, 83], ⟨467, false, (260043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 83, 39, 91, 60, 8], ⟨57, true, (80371/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 84, 40, 92, 60, 56, 6], ⟨17, true, (16041/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [9, 85, 41, 93, 104, 14], ⟨67, false, (29653/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 86, 42, 94, 36, 77, 103], ⟨78, false, (451507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 87, 43, 95, 96, 10], ⟨157, true, (32619/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 0, 90, 93, 47, 13, 10], ⟨67, true, (132899/1000000)⟩⟩]
def state53 : List Endpoint := [⟨67, true, (132899/1000000)⟩, ⟨157, true, (32619/250000)⟩, ⟨78, false, (451507/1000000)⟩, ⟨67, false, (29653/125000)⟩, ⟨17, true, (16041/100000)⟩, ⟨57, true, (80371/500000)⟩, ⟨467, false, (260043/1000000)⟩, ⟨268, true, (64271/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 1, 91, 94, 53, 37, 62], ⟨78, true, (234553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [71, 2, 92, 95, 17, 64, 43], ⟨678, true, (11451/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [71, 51, 92, 93, 60, 34, 32], ⟨278, true, (59623/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [72, 52, 93, 94, 79, 55], ⟨279, false, (258939/500000)⟩⟩, ⟨.polynomial 58, [4, 93], ⟨35, true, (732749/1000000)⟩⟩, ⟨.polynomial 59, [107, 25], ⟨249, true, (732913/1000000)⟩⟩, ⟨.polynomial 60, [115, 6, 108], ⟨27, true, (318899/1000000)⟩⟩, ⟨.polynomial 89, [116, 113, 14], ⟨28, true, (157271/500000)⟩⟩]
def state54 : List Endpoint := [⟨28, true, (157271/500000)⟩, ⟨27, true, (318899/1000000)⟩, ⟨249, true, (732913/1000000)⟩, ⟨35, true, (732749/1000000)⟩, ⟨279, false, (258939/500000)⟩, ⟨278, true, (59623/250000)⟩, ⟨678, true, (11451/62500)⟩, ⟨78, true, (234553/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 87, [116, 56, 25], ⟨34, true, (404499/1000000)⟩⟩, ⟨.polynomial 61, [117, 20, 105], ⟨13, true, (153453/500000)⟩⟩, ⟨.polynomial 88, [118, 10, 55], ⟨37, true, (403573/1000000)⟩⟩, ⟨.polynomial 63, [16, 10, 99], ⟨58, true, (97659/200000)⟩⟩, ⟨.polynomial 82, [21, 113, 59], ⟨239, true, (352573/1000000)⟩⟩, ⟨.polynomial 64, [117, 21, 25], ⟨125, true, (426703/1000000)⟩⟩, ⟨.polynomial 65, [117, 11, 102], ⟨258, true, (106123/250000)⟩⟩, ⟨.polynomial 67, [23, 117, 34], ⟨127, true, (184791/500000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (184791/500000)⟩, ⟨258, true, (106123/250000)⟩, ⟨125, true, (426703/1000000)⟩, ⟨239, true, (352573/1000000)⟩, ⟨58, true, (97659/200000)⟩, ⟨37, true, (403573/1000000)⟩, ⟨13, true, (153453/500000)⟩, ⟨34, true, (404499/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨127, true, (184791/500000)⟩, ⟨258, true, (106123/250000)⟩, ⟨125, true, (426703/1000000)⟩, ⟨239, true, (352573/1000000)⟩, ⟨58, true, (97659/200000)⟩, ⟨37, true, (403573/1000000)⟩, ⟨13, true, (153453/500000)⟩, ⟨34, true, (404499/1000000)⟩, ⟨28, true, (157271/500000)⟩, ⟨27, true, (318899/1000000)⟩, ⟨249, true, (732913/1000000)⟩, ⟨35, true, (732749/1000000)⟩, ⟨279, false, (258939/500000)⟩, ⟨278, true, (59623/250000)⟩, ⟨678, true, (11451/62500)⟩, ⟨78, true, (234553/1000000)⟩, ⟨67, true, (132899/1000000)⟩, ⟨157, true, (32619/250000)⟩, ⟨78, false, (451507/1000000)⟩, ⟨67, false, (29653/125000)⟩, ⟨17, true, (16041/100000)⟩, ⟨467, false, (260043/1000000)⟩, ⟨268, true, (64271/500000)⟩, ⟨16, true, (60453/500000)⟩, ⟨356, false, (538649/1000000)⟩, ⟨478, true, (25377/250000)⟩, ⟨468, true, (126273/1000000)⟩, ⟨56, false, (38687/100000)⟩, ⟨167, true, (91669/500000)⟩, ⟨146, true, (114523/500000)⟩, ⟨135, false, (20801/25000)⟩, ⟨234, true, (34181/250000)⟩, ⟨47, false, (343019/1000000)⟩, ⟨29, true, (156657/1000000)⟩, ⟨59, true, (18049/125000)⟩, ⟨149, true, (17091/50000)⟩, ⟨356, true, (181837/500000)⟩, ⟨279, true, (17233/50000)⟩, ⟨259, true, (198491/500000)⟩, ⟨245, true, (8309/20000)⟩, ⟨235, true, (420027/1000000)⟩, ⟨39, true, (81527/200000)⟩, ⟨38, true, (361399/1000000)⟩, ⟨689, true, (64901/250000)⟩, ⟨347, true, (162361/1000000)⟩, ⟨47, true, (35747/250000)⟩, ⟨237, true, (234027/1000000)⟩, ⟨46, true, (29699/250000)⟩, ⟨345, true, (4199/25000)⟩, ⟨129, true, (7617/50000)⟩, ⟨489, true, (113083/1000000)⟩, ⟨15, true, (35829/250000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 29, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 47, 49, 50, 52, 54, 55, 57, 59, 60, 62, 64, 67, 68, 73, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 90, [22, 84, 43], ⟨289, true, (240573/500000)⟩⟩, ⟨.polynomial 71, [78, 75, 18], ⟨145, true, (79119/250000)⟩⟩, ⟨.polynomial 73, [74, 73, 16], ⟨568, true, (5769/15625)⟩⟩, ⟨.polynomial 0, [9, 7, 45, 54, 70], ⟨18, true, (14941/62500)⟩⟩, ⟨.polynomial 1, [15, 94, 10, 38, 69], ⟨15, true, (144257/1000000)⟩⟩, ⟨.polynomial 2, [16, 94, 96, 9, 71], ⟨56, true, (200691/1000000)⟩⟩, ⟨.polynomial 83, [52, 90, 9, 91, 18], ⟨236, true, (105341/1000000)⟩⟩, ⟨.polynomial 94, [7, 91, 56, 92, 19], ⟨126, true, (46863/500000)⟩⟩]
def state56 : List Endpoint := [⟨126, true, (46863/500000)⟩, ⟨236, true, (105341/1000000)⟩, ⟨56, true, (200691/1000000)⟩, ⟨15, true, (144257/1000000)⟩, ⟨18, true, (14941/62500)⟩, ⟨568, true, (5769/15625)⟩, ⟨145, true, (79119/250000)⟩, ⟨289, true, (240573/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 91, [93, 7, 92, 21, 20], ⟨268, true, (129231/1000000)⟩⟩, ⟨.polynomial 4, [20, 91, 51, 57, 77], ⟨358, true, (85127/500000)⟩⟩, ⟨.polynomial 5, [41, 60, 20, 92, 66], ⟨248, true, (107397/1000000)⟩⟩, ⟨.polynomial 6, [0, 86, 21, 87, 72], ⟨489, true, (113259/1000000)⟩⟩, ⟨.polynomial 7, [100, 85, 22, 86, 64], ⟨247, true, (229659/1000000)⟩⟩, ⟨.polynomial 8, [96, 89, 95, 11, 70], ⟨148, true, (149417/1000000)⟩⟩, ⟨.polynomial 10, [25, 86, 8, 94, 38], ⟨57, true, (80581/500000)⟩⟩, ⟨.polynomial 95, [95, 12, 5, 87, 39], ⟨578, true, (93141/1000000)⟩⟩]
def state57 : List Endpoint := [⟨578, true, (93141/1000000)⟩, ⟨57, true, (80581/500000)⟩, ⟨148, true, (149417/1000000)⟩, ⟨247, true, (229659/1000000)⟩, ⟨489, true, (113259/1000000)⟩, ⟨248, true, (107397/1000000)⟩, ⟨358, true, (85127/500000)⟩, ⟨268, true, (129231/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 12, [22, 51, 106, 99, 70], ⟨14, true, (14427/62500)⟩⟩, ⟨.polynomial 84, [108, 14, 106, 53, 44], ⟨368, true, (8809/50000)⟩⟩, ⟨.polynomial 13, [60, 94, 22, 100, 73], ⟨48, true, (171791/1000000)⟩⟩, ⟨.polynomial 14, [52, 54, 109, 29, 83], ⟨129, true, (38381/250000)⟩⟩, ⟨.polynomial 16, [55, 112, 0, 67, 30, 43, 80], ⟨69, true, (80533/500000)⟩⟩, ⟨.polynomial 18, [97, 26, 11, 66, 103, 6, 39], ⟨345, true, (532/3125)⟩⟩, ⟨.polynomial 76, [57, 30, 2, 3, 32, 18, 82], ⟨89, true, (71819/200000)⟩⟩, ⟨.polynomial 77, [110, 0, 107, 27, 61, 112, 92], ⟨569, true, (4277/20000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (4277/20000)⟩, ⟨89, true, (71819/200000)⟩, ⟨345, true, (532/3125)⟩, ⟨69, true, (80533/500000)⟩, ⟨129, true, (38381/250000)⟩, ⟨48, true, (171791/1000000)⟩, ⟨368, true, (8809/50000)⟩, ⟨14, true, (14427/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 19, [109, 1, 61, 113, 108, 39, 93], ⟨679, true, (40313/250000)⟩⟩, ⟨.polynomial 20, [32, 112, 72, 65, 116, 64, 95], ⟨346, true, (193809/1000000)⟩⟩, ⟨.polynomial 22, [100, 27, 51, 28, 12, 112, 87], ⟨178, true, (70063/500000)⟩⟩, ⟨.polynomial 23, [101, 65, 100, 29, 62, 113, 88], ⟨179, true, (157089/1000000)⟩⟩, ⟨.polynomial 24, [54, 61, 117, 38, 9, 112, 86], ⟨46, true, (59773/500000)⟩⟩, ⟨.polynomial 27, [64, 22, 9, 3, 39, 108, 89], ⟨369, true, (31117/200000)⟩⟩, ⟨.polynomial 28, [70, 104, 110, 118, 116, 113, 83], ⟨237, true, (234043/1000000)⟩⟩, ⟨.polynomial 29, [67, 105, 103, 114, 111, 60, 84], ⟨367, true, (35577/200000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (35577/200000)⟩, ⟨237, true, (234043/1000000)⟩, ⟨369, true, (31117/200000)⟩, ⟨46, true, (59773/500000)⟩, ⟨179, true, (157089/1000000)⟩, ⟨178, true, (70063/500000)⟩, ⟨346, true, (193809/1000000)⟩, ⟨679, true, (40313/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (35577/200000)⟩, ⟨237, true, (234043/1000000)⟩, ⟨369, true, (31117/200000)⟩, ⟨46, true, (59773/500000)⟩, ⟨179, true, (157089/1000000)⟩, ⟨178, true, (70063/500000)⟩, ⟨346, true, (193809/1000000)⟩, ⟨679, true, (40313/250000)⟩, ⟨569, true, (4277/20000)⟩, ⟨345, true, (532/3125)⟩, ⟨69, true, (80533/500000)⟩, ⟨129, true, (38381/250000)⟩, ⟨48, true, (171791/1000000)⟩, ⟨368, true, (8809/50000)⟩, ⟨14, true, (14427/62500)⟩, ⟨578, true, (93141/1000000)⟩, ⟨57, true, (80581/500000)⟩, ⟨148, true, (149417/1000000)⟩, ⟨247, true, (229659/1000000)⟩, ⟨489, true, (113259/1000000)⟩, ⟨248, true, (107397/1000000)⟩, ⟨358, true, (85127/500000)⟩, ⟨268, true, (129231/1000000)⟩, ⟨126, true, (46863/500000)⟩, ⟨236, true, (105341/1000000)⟩, ⟨56, true, (200691/1000000)⟩, ⟨15, true, (144257/1000000)⟩, ⟨18, true, (14941/62500)⟩, ⟨568, true, (5769/15625)⟩, ⟨145, true, (79119/250000)⟩, ⟨13, true, (153453/500000)⟩, ⟨27, true, (318899/1000000)⟩, ⟨249, true, (732913/1000000)⟩, ⟨35, true, (732749/1000000)⟩, ⟨279, false, (258939/500000)⟩, ⟨278, true, (59623/250000)⟩, ⟨678, true, (11451/62500)⟩, ⟨78, true, (234553/1000000)⟩, ⟨67, true, (132899/1000000)⟩, ⟨157, true, (32619/250000)⟩, ⟨67, false, (29653/125000)⟩, ⟨17, true, (16041/100000)⟩, ⟨467, false, (260043/1000000)⟩, ⟨478, true, (25377/250000)⟩, ⟨468, true, (126273/1000000)⟩, ⟨167, true, (91669/500000)⟩, ⟨135, false, (20801/25000)⟩, ⟨47, false, (343019/1000000)⟩, ⟨149, true, (17091/50000)⟩, ⟨39, true, (81527/200000)⟩, ⟨38, true, (361399/1000000)⟩, ⟨347, true, (162361/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (712823/1000000)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 57, 58, 60, 62, 64, 67, 73, 74, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 31, [33, 73, 26, 51, 30, 76, 46], ⟨47, true, (28871/200000)⟩⟩, ⟨.polynomial 78, [34, 44, 22, 0, 51, 77, 64], ⟨347, true, (163767/1000000)⟩⟩, ⟨.polynomial 96, [32, 74, 91, 0, 51, 75, 49], ⟨139, true, (14883/62500)⟩⟩, ⟨.polynomial 34, [83, 91, 29, 16, 33, 31, 70], ⟨168, true, (110633/500000)⟩⟩, ⟨.polynomial 35, [52, 26, 15, 48, 36, 0, 64], ⟨689, true, (1639/6250)⟩⟩, ⟨.polynomial 80, [95, 8, 11], ⟨34, true, (81271/200000)⟩⟩, ⟨.polynomial 85, [96, 44, 6], ⟨37, true, (50473/125000)⟩⟩, ⟨.polynomial 38, [97, 95, 20], ⟨38, true, (18109/50000)⟩⟩]
def state60 : List Endpoint := [⟨38, true, (18109/50000)⟩, ⟨37, true, (50473/125000)⟩, ⟨34, true, (81271/200000)⟩, ⟨689, true, (1639/6250)⟩, ⟨168, true, (110633/500000)⟩, ⟨139, true, (14883/62500)⟩, ⟨347, true, (163767/1000000)⟩, ⟨47, true, (28871/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 92, [98, 18, 10], ⟨39, true, (409651/1000000)⟩⟩, ⟨.polynomial 39, [25, 46, 24], ⟨58, true, (61107/125000)⟩⟩, ⟨.polynomial 40, [11, 95, 89], ⟨235, true, (420043/1000000)⟩⟩, ⟨.polynomial 81, [35, 94, 13], ⟨239, true, (176963/500000)⟩⟩, ⟨.polynomial 41, [30, 97, 88], ⟨245, true, (415659/1000000)⟩⟩, ⟨.polynomial 44, [99, 96, 21], ⟨259, true, (7997/20000)⟩⟩, ⟨.polynomial 45, [37, 98, 59], ⟨127, true, (23129/62500)⟩⟩, ⟨.polynomial 46, [38, 37, 11], ⟨128, true, (444223/1000000)⟩⟩]
def state61 : List Endpoint := [⟨128, true, (444223/1000000)⟩, ⟨127, true, (23129/62500)⟩, ⟨259, true, (7997/20000)⟩, ⟨245, true, (415659/1000000)⟩, ⟨239, true, (176963/500000)⟩, ⟨235, true, (420043/1000000)⟩, ⟨58, true, (61107/125000)⟩, ⟨39, true, (409651/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 47, [100, 99, 23], ⟨279, true, (86813/250000)⟩⟩, ⟨.polynomial 48, [39, 100, 12], ⟨289, true, (484471/1000000)⟩⟩, ⟨.polynomial 49, [16, 95, 90], ⟨349, true, (349767/1000000)⟩⟩, ⟨.polynomial 50, [98, 19, 90], ⟨356, true, (72777/200000)⟩⟩, ⟨.polynomial 51, [93, 92, 24], ⟨149, true, (343089/1000000)⟩⟩, ⟨.polynomial 52, [60, 36, 26], ⟨158, true, (363743/1000000)⟩⟩, ⟨.polynomial 53, [93, 37, 58], ⟨568, true, (369357/1000000)⟩⟩, ⟨.polynomial 54, [9, 93], ⟨59, true, (29087/200000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (29087/200000)⟩, ⟨568, true, (369357/1000000)⟩, ⟨158, true, (363743/1000000)⟩, ⟨149, true, (343089/1000000)⟩, ⟨356, true, (72777/200000)⟩, ⟨349, true, (349767/1000000)⟩, ⟨289, true, (484471/1000000)⟩, ⟨279, true, (86813/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [55, 58], ⟨29, true, (157461/1000000)⟩⟩, ⟨.polynomial 93, [67, 65], ⟨47, false, (6771/20000)⟩⟩, ⟨.polynomial 57, [15, 87], ⟨234, true, (136729/1000000)⟩⟩, ⟨.polynomial 97, [56], ⟨134, false, (170881/250000)⟩⟩, ⟨.polynomial 86, [37], ⟨135, false, (2593/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 51, 117, 120, 43, 116, 46], ⟨146, true, (57401/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 52, 118, 121, 29, 48, 73], ⟨467, true, (133763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [100, 53, 119, 122, 72, 16, 36], ⟨167, true, (36897/200000)⟩⟩]
def state63 : List Endpoint := [⟨167, true, (36897/200000)⟩, ⟨467, true, (133763/1000000)⟩, ⟨146, true, (57401/250000)⟩, ⟨135, false, (2593/3125)⟩, ⟨134, false, (170881/250000)⟩, ⟨234, true, (136729/1000000)⟩, ⟨47, false, (6771/20000)⟩, ⟨29, true, (157461/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [99, 12, 57, 122, 99], ⟨56, false, (386659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [100, 13, 58, 123, 27, 42], ⟨346, true, (9703/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [101, 14, 59, 124, 46, 115, 109], ⟨468, true, (31747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [102, 114, 51, 28, 47, 116, 110], ⟨478, true, (50843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [102, 49, 124, 126, 69, 26], ⟨56, true, (12549/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [103, 50, 125, 127, 104, 58], ⟨356, false, (53827/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [104, 51, 126, 128, 64, 118, 16], ⟨156, true, (60327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [101, 41, 122, 63, 131, 69, 128], ⟨16, true, (120907/1000000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (120907/1000000)⟩, ⟨156, true, (60327/250000)⟩, ⟨356, false, (53827/100000)⟩, ⟨56, true, (12549/62500)⟩, ⟨478, true, (50843/500000)⟩, ⟨468, true, (31747/250000)⟩, ⟨346, true, (9703/50000)⟩, ⟨56, false, (386659/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨16, true, (120907/1000000)⟩, ⟨156, true, (60327/250000)⟩, ⟨356, false, (53827/100000)⟩, ⟨56, true, (12549/62500)⟩, ⟨478, true, (50843/500000)⟩, ⟨468, true, (31747/250000)⟩, ⟨346, true, (9703/50000)⟩, ⟨56, false, (386659/1000000)⟩, ⟨167, true, (36897/200000)⟩, ⟨467, true, (133763/1000000)⟩, ⟨146, true, (57401/250000)⟩, ⟨135, false, (2593/3125)⟩, ⟨134, false, (170881/250000)⟩, ⟨234, true, (136729/1000000)⟩, ⟨47, false, (6771/20000)⟩, ⟨29, true, (157461/1000000)⟩, ⟨59, true, (29087/200000)⟩, ⟨568, true, (369357/1000000)⟩, ⟨149, true, (343089/1000000)⟩, ⟨356, true, (72777/200000)⟩, ⟨349, true, (349767/1000000)⟩, ⟨289, true, (484471/1000000)⟩, ⟨279, true, (86813/250000)⟩, ⟨128, true, (444223/1000000)⟩, ⟨127, true, (23129/62500)⟩, ⟨259, true, (7997/20000)⟩, ⟨245, true, (415659/1000000)⟩, ⟨239, true, (176963/500000)⟩, ⟨235, true, (420043/1000000)⟩, ⟨58, true, (61107/125000)⟩, ⟨39, true, (409651/1000000)⟩, ⟨38, true, (18109/50000)⟩, ⟨689, true, (1639/6250)⟩, ⟨168, true, (110633/500000)⟩, ⟨139, true, (14883/62500)⟩, ⟨347, true, (163767/1000000)⟩, ⟨47, true, (28871/200000)⟩, ⟨367, true, (35577/200000)⟩, ⟨237, true, (234043/1000000)⟩, ⟨369, true, (31117/200000)⟩, ⟨46, true, (59773/500000)⟩, ⟨179, true, (157089/1000000)⟩, ⟨679, true, (40313/250000)⟩, ⟨345, true, (532/3125)⟩, ⟨129, true, (38381/250000)⟩, ⟨48, true, (171791/1000000)⟩, ⟨247, true, (229659/1000000)⟩, ⟨489, true, (113259/1000000)⟩, ⟨248, true, (107397/1000000)⟩, ⟨358, true, (85127/500000)⟩, ⟨15, true, (144257/1000000)⟩, ⟨18, true, (14941/62500)⟩, ⟨13, true, (153453/500000)⟩, ⟨35, true, (732749/1000000)⟩, ⟨279, false, (258939/500000)⟩, ⟨278, true, (59623/250000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 49, 51, 52, 58, 59, 60, 61, 66, 67, 70, 73, 74, 75, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [63, 75, 22, 46, 63], ⟨247, false, (429027/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [55, 43, 87, 88, 39, 28], ⟨236, true, (52793/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [56, 44, 88, 89, 26, 46], ⟨126, true, (3761/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [57, 45, 89, 90, 58, 24], ⟨268, true, (32457/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [58, 46, 90, 91, 3, 79], ⟨467, false, (129119/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 79, 42, 87, 58, 8], ⟨57, true, (161291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 80, 43, 88, 58, 56, 6], ⟨17, true, (160759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [9, 81, 44, 89, 100, 14], ⟨67, false, (236981/1000000)⟩⟩]
def state65 : List Endpoint := [⟨67, false, (236981/1000000)⟩, ⟨17, true, (160759/1000000)⟩, ⟨57, true, (161291/1000000)⟩, ⟨467, false, (129119/500000)⟩, ⟨268, true, (32457/250000)⟩, ⟨126, true, (3761/40000)⟩, ⟨236, true, (52793/500000)⟩, ⟨247, false, (429027/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 82, 45, 90, 39, 74, 99], ⟨78, false, (5639/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 83, 46, 91, 92, 10], ⟨157, true, (65357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [12, 84, 47, 92, 59, 27], ⟨578, true, (93231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 1, 87, 90, 51, 14, 11], ⟨67, true, (66797/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 2, 88, 91, 57, 41, 63], ⟨78, true, (59289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 3, 89, 92, 18, 30, 46], ⟨678, true, (46061/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [70, 55, 89, 90, 62, 37, 35], ⟨278, true, (240067/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [71, 56, 90, 91, 78, 59], ⟨279, false, (258829/500000)⟩⟩]
def state66 : List Endpoint := [⟨279, false, (258829/500000)⟩, ⟨278, true, (240067/1000000)⟩, ⟨678, true, (46061/250000)⟩, ⟨78, true, (59289/250000)⟩, ⟨67, true, (66797/500000)⟩, ⟨578, true, (93231/1000000)⟩, ⟨157, true, (65357/500000)⟩, ⟨78, false, (5639/12500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 58, [4, 90], ⟨35, true, (183361/250000)⟩⟩, ⟨.polynomial 59, [104, 26], ⟨249, true, (733613/1000000)⟩⟩, ⟨.polynomial 60, [112, 6, 105], ⟨27, true, (159797/500000)⟩⟩, ⟨.polynomial 89, [113, 110, 15], ⟨28, true, (78957/250000)⟩⟩, ⟨.polynomial 87, [113, 60, 26], ⟨34, true, (203303/500000)⟩⟩, ⟨.polynomial 61, [114, 21, 102], ⟨13, true, (306907/1000000)⟩⟩, ⟨.polynomial 88, [115, 10, 59], ⟨37, true, (404479/1000000)⟩⟩, ⟨.polynomial 63, [17, 10, 12], ⟨58, true, (245839/500000)⟩⟩]
def state67 : List Endpoint := [⟨58, true, (245839/500000)⟩, ⟨37, true, (404479/1000000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨34, true, (203303/500000)⟩, ⟨28, true, (78957/250000)⟩, ⟨27, true, (159797/500000)⟩, ⟨249, true, (733613/1000000)⟩, ⟨35, true, (183361/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 82, [22, 110, 63], ⟨239, true, (354171/1000000)⟩⟩, ⟨.polynomial 64, [114, 22, 26], ⟨125, true, (428333/1000000)⟩⟩, ⟨.polynomial 65, [114, 11, 15], ⟨258, true, (213149/500000)⟩⟩, ⟨.polynomial 67, [24, 114, 35], ⟨127, true, (37151/100000)⟩⟩, ⟨.polynomial 90, [24, 114, 60], ⟨289, true, (121267/250000)⟩⟩, ⟨.polynomial 71, [108, 105, 19], ⟨145, true, (158357/500000)⟩⟩, ⟨.polynomial 73, [104, 19, 16], ⟨568, true, (14819/40000)⟩⟩, ⟨.polynomial 0, [9, 7, 62, 81, 101], ⟨18, true, (30103/125000)⟩⟩]
def state68 : List Endpoint := [⟨18, true, (30103/125000)⟩, ⟨568, true, (14819/40000)⟩, ⟨145, true, (158357/500000)⟩, ⟨289, true, (121267/250000)⟩, ⟨127, true, (37151/100000)⟩, ⟨258, true, (213149/500000)⟩, ⟨125, true, (428333/1000000)⟩, ⟨239, true, (354171/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨18, true, (30103/125000)⟩, ⟨568, true, (14819/40000)⟩, ⟨145, true, (158357/500000)⟩, ⟨289, true, (121267/250000)⟩, ⟨127, true, (37151/100000)⟩, ⟨258, true, (213149/500000)⟩, ⟨125, true, (428333/1000000)⟩, ⟨239, true, (354171/1000000)⟩, ⟨58, true, (245839/500000)⟩, ⟨37, true, (404479/1000000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨34, true, (203303/500000)⟩, ⟨28, true, (78957/250000)⟩, ⟨27, true, (159797/500000)⟩, ⟨249, true, (733613/1000000)⟩, ⟨35, true, (183361/250000)⟩, ⟨279, false, (258829/500000)⟩, ⟨278, true, (240067/1000000)⟩, ⟨678, true, (46061/250000)⟩, ⟨78, true, (59289/250000)⟩, ⟨67, true, (66797/500000)⟩, ⟨157, true, (65357/500000)⟩, ⟨78, false, (5639/12500)⟩, ⟨67, false, (236981/1000000)⟩, ⟨17, true, (160759/1000000)⟩, ⟨467, false, (129119/500000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨356, false, (53827/100000)⟩, ⟨478, true, (50843/500000)⟩, ⟨468, true, (31747/250000)⟩, ⟨56, false, (386659/1000000)⟩, ⟨167, true, (36897/200000)⟩, ⟨146, true, (57401/250000)⟩, ⟨135, false, (2593/3125)⟩, ⟨134, false, (170881/250000)⟩, ⟨234, true, (136729/1000000)⟩, ⟨47, false, (6771/20000)⟩, ⟨29, true, (157461/1000000)⟩, ⟨59, true, (29087/200000)⟩, ⟨149, true, (343089/1000000)⟩, ⟨356, true, (72777/200000)⟩, ⟨349, true, (349767/1000000)⟩, ⟨279, true, (86813/250000)⟩, ⟨259, true, (7997/20000)⟩, ⟨245, true, (415659/1000000)⟩, ⟨235, true, (420043/1000000)⟩, ⟨39, true, (409651/1000000)⟩, ⟨38, true, (18109/50000)⟩, ⟨139, true, (14883/62500)⟩, ⟨347, true, (163767/1000000)⟩, ⟨47, true, (28871/200000)⟩, ⟨237, true, (234043/1000000)⟩, ⟨46, true, (59773/500000)⟩, ⟨345, true, (532/3125)⟩, ⟨129, true, (38381/250000)⟩, ⟨489, true, (113259/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 32, 34, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 57, 58, 60, 62, 63, 66, 67, 68, 70, 72, 75, 76, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 1, [15, 92, 10, 38, 68], ⟨15, true, (144751/1000000)⟩⟩, ⟨.polynomial 2, [16, 92, 94, 9, 70], ⟨56, true, (100681/500000)⟩⟩, ⟨.polynomial 83, [53, 88, 9, 89, 18], ⟨236, true, (4227/40000)⟩⟩, ⟨.polynomial 94, [7, 89, 57, 90, 19], ⟨126, true, (3773/40000)⟩⟩, ⟨.polynomial 91, [91, 7, 90, 21, 20], ⟨268, true, (65137/500000)⟩⟩, ⟨.polynomial 4, [20, 89, 52, 58, 76], ⟨358, true, (42901/250000)⟩⟩, ⟨.polynomial 5, [41, 61, 20, 90, 66], ⟨248, true, (13439/125000)⟩⟩, ⟨.polynomial 6, [0, 84, 21, 85, 72], ⟨489, true, (113369/1000000)⟩⟩]
def state69 : List Endpoint := [⟨489, true, (113369/1000000)⟩, ⟨248, true, (13439/125000)⟩, ⟨358, true, (42901/250000)⟩, ⟨268, true, (65137/500000)⟩, ⟨126, true, (3773/40000)⟩, ⟨236, true, (4227/40000)⟩, ⟨56, true, (100681/500000)⟩, ⟨15, true, (144751/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 7, [98, 83, 22, 84, 64], ⟨247, true, (229789/1000000)⟩⟩, ⟨.polynomial 8, [94, 87, 93, 11, 70], ⟨148, true, (149463/1000000)⟩⟩, ⟨.polynomial 10, [25, 84, 8, 92, 37], ⟨57, true, (161511/1000000)⟩⟩, ⟨.polynomial 95, [93, 12, 5, 85, 38], ⟨578, true, (46829/500000)⟩⟩, ⟨.polynomial 12, [22, 51, 104, 97, 70], ⟨14, true, (57861/250000)⟩⟩, ⟨.polynomial 84, [106, 14, 104, 53, 43], ⟨368, true, (176629/1000000)⟩⟩, ⟨.polynomial 13, [61, 92, 22, 98, 73], ⟨48, true, (21579/125000)⟩⟩, ⟨.polynomial 14, [52, 54, 107, 29, 82], ⟨129, true, (30841/200000)⟩⟩]
def state70 : List Endpoint := [⟨129, true, (30841/200000)⟩, ⟨48, true, (21579/125000)⟩, ⟨368, true, (176629/1000000)⟩, ⟨14, true, (57861/250000)⟩, ⟨578, true, (46829/500000)⟩, ⟨57, true, (161511/1000000)⟩, ⟨148, true, (149463/1000000)⟩, ⟨247, true, (229789/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 16, [55, 110, 0, 68, 30, 42, 80], ⟨69, true, (16153/100000)⟩⟩, ⟨.polynomial 18, [95, 26, 11, 67, 101, 6, 39], ⟨345, true, (21449/125000)⟩⟩, ⟨.polynomial 76, [57, 30, 2, 3, 32, 18, 82], ⟨89, true, (362059/1000000)⟩⟩, ⟨.polynomial 77, [108, 0, 105, 27, 62, 110, 91], ⟨569, true, (107717/500000)⟩⟩, ⟨.polynomial 19, [107, 1, 62, 111, 106, 39, 92], ⟨679, true, (81327/500000)⟩⟩, ⟨.polynomial 98, [60, 68, 69, 6, 62, 21, 55], ⟨89, true, (365167/1000000)⟩⟩, ⟨.polynomial 20, [33, 111, 74, 67, 115, 66, 95], ⟨346, true, (194627/1000000)⟩⟩, ⟨.polynomial 22, [99, 28, 51, 29, 13, 111, 88], ⟨178, true, (70363/500000)⟩⟩]
def state71 : List Endpoint := [⟨178, true, (70363/500000)⟩, ⟨346, true, (194627/1000000)⟩, ⟨89, true, (365167/1000000)⟩, ⟨679, true, (81327/500000)⟩, ⟨569, true, (107717/500000)⟩, ⟨89, true, (362059/1000000)⟩, ⟨345, true, (21449/125000)⟩, ⟨69, true, (16153/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 23, [100, 67, 99, 30, 63, 112, 89], ⟨179, true, (157867/1000000)⟩⟩, ⟨.polynomial 24, [54, 62, 116, 39, 10, 111, 87], ⟨46, true, (119957/1000000)⟩⟩, ⟨.polynomial 27, [65, 23, 10, 3, 40, 107, 90], ⟨369, true, (156249/1000000)⟩⟩, ⟨.polynomial 28, [72, 103, 109, 117, 115, 112, 84], ⟨237, true, (117023/500000)⟩⟩, ⟨.polynomial 29, [68, 104, 102, 113, 110, 60, 85], ⟨367, true, (5563/31250)⟩⟩, ⟨.polynomial 31, [44, 105, 28, 78, 39, 108, 62], ⟨47, true, (36293/250000)⟩⟩, ⟨.polynomial 78, [45, 58, 24, 0, 77, 109, 96], ⟨347, true, (164519/1000000)⟩⟩, ⟨.polynomial 96, [41, 106, 123, 0, 77, 107, 67], ⟨139, true, (15127/62500)⟩⟩]
def state72 : List Endpoint := [⟨139, true, (15127/62500)⟩, ⟨347, true, (164519/1000000)⟩, ⟨47, true, (36293/250000)⟩, ⟨367, true, (5563/31250)⟩, ⟨237, true, (117023/500000)⟩, ⟨369, true, (156249/1000000)⟩, ⟨46, true, (119957/1000000)⟩, ⟨179, true, (157867/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨139, true, (15127/62500)⟩, ⟨347, true, (164519/1000000)⟩, ⟨47, true, (36293/250000)⟩, ⟨367, true, (5563/31250)⟩, ⟨237, true, (117023/500000)⟩, ⟨369, true, (156249/1000000)⟩, ⟨46, true, (119957/1000000)⟩, ⟨179, true, (157867/1000000)⟩, ⟨178, true, (70363/500000)⟩, ⟨89, true, (365167/1000000)⟩, ⟨679, true, (81327/500000)⟩, ⟨569, true, (107717/500000)⟩, ⟨345, true, (21449/125000)⟩, ⟨69, true, (16153/100000)⟩, ⟨129, true, (30841/200000)⟩, ⟨48, true, (21579/125000)⟩, ⟨368, true, (176629/1000000)⟩, ⟨14, true, (57861/250000)⟩, ⟨578, true, (46829/500000)⟩, ⟨57, true, (161511/1000000)⟩, ⟨148, true, (149463/1000000)⟩, ⟨247, true, (229789/1000000)⟩, ⟨489, true, (113369/1000000)⟩, ⟨248, true, (13439/125000)⟩, ⟨358, true, (42901/250000)⟩, ⟨268, true, (65137/500000)⟩, ⟨126, true, (3773/40000)⟩, ⟨56, true, (100681/500000)⟩, ⟨15, true, (144751/1000000)⟩, ⟨18, true, (30103/125000)⟩, ⟨568, true, (14819/40000)⟩, ⟨145, true, (158357/500000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨27, true, (159797/500000)⟩, ⟨249, true, (733613/1000000)⟩, ⟨35, true, (183361/250000)⟩, ⟨279, false, (258829/500000)⟩, ⟨278, true, (240067/1000000)⟩, ⟨678, true, (46061/250000)⟩, ⟨78, true, (59289/250000)⟩, ⟨67, true, (66797/500000)⟩, ⟨157, true, (65357/500000)⟩, ⟨67, false, (236981/1000000)⟩, ⟨17, true, (160759/1000000)⟩, ⟨467, false, (129119/500000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨478, true, (50843/500000)⟩, ⟨468, true, (31747/250000)⟩, ⟨167, true, (36897/200000)⟩, ⟨149, true, (343089/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 63, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 34, [77, 85, 28, 16, 32, 30, 64], ⟨168, true, (44381/200000)⟩⟩, ⟨.polynomial 35, [50, 26, 15, 48, 35, 0, 59], ⟨689, true, (263799/1000000)⟩⟩, ⟨.polynomial 85, [89, 42, 5], ⟨37, true, (40461/100000)⟩⟩, ⟨.polynomial 38, [90, 88, 19], ⟨38, true, (362629/1000000)⟩⟩, ⟨.polynomial 92, [91, 17, 9], ⟨39, true, (410779/1000000)⟩⟩, ⟨.polynomial 39, [24, 44, 23], ⟨58, true, (19693/40000)⟩⟩, ⟨.polynomial 40, [10, 88, 82], ⟨235, true, (210023/500000)⟩⟩, ⟨.polynomial 44, [90, 87, 18], ⟨259, true, (200717/500000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (200717/500000)⟩, ⟨235, true, (210023/500000)⟩, ⟨58, true, (19693/40000)⟩, ⟨39, true, (410779/1000000)⟩, ⟨38, true, (362629/1000000)⟩, ⟨37, true, (40461/100000)⟩, ⟨689, true, (263799/1000000)⟩, ⟨168, true, (44381/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 45, [34, 89, 56], ⟨127, true, (37181/100000)⟩⟩, ⟨.polynomial 46, [35, 34, 8], ⟨128, true, (55813/125000)⟩⟩, ⟨.polynomial 47, [91, 90, 20], ⟨279, true, (174327/500000)⟩⟩, ⟨.polynomial 48, [36, 91, 9], ⟨289, true, (487073/1000000)⟩⟩, ⟨.polynomial 49, [13, 86, 81], ⟨349, true, (350519/1000000)⟩⟩, ⟨.polynomial 50, [89, 16, 81], ⟨356, true, (22751/62500)⟩⟩, ⟨.polynomial 51, [84, 83, 21], ⟨149, true, (343867/1000000)⟩⟩, ⟨.polynomial 52, [56, 33, 23], ⟨158, true, (182549/500000)⟩⟩]
def state74 : List Endpoint := [⟨158, true, (182549/500000)⟩, ⟨149, true, (343867/1000000)⟩, ⟨356, true, (22751/62500)⟩, ⟨349, true, (350519/1000000)⟩, ⟨289, true, (487073/1000000)⟩, ⟨279, true, (174327/500000)⟩, ⟨128, true, (55813/125000)⟩, ⟨127, true, (37181/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 53, [84, 34, 54], ⟨568, true, (185451/500000)⟩⟩, ⟨.polynomial 54, [9, 84], ⟨59, true, (146011/1000000)⟩⟩, ⟨.polynomial 55, [51, 54], ⟨29, true, (157873/1000000)⟩⟩, ⟨.polynomial 93, [63, 61], ⟨47, false, (10503/31250)⟩⟩, ⟨.polynomial 57, [13, 79], ⟨234, true, (13673/100000)⟩⟩, ⟨.polynomial 97, [52], ⟨134, false, (341643/500000)⟩⟩, ⟨.polynomial 86, [34], ⟨135, false, (103551/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 48, 108, 111, 40, 107, 43], ⟨146, true, (45987/200000)⟩⟩]
def state75 : List Endpoint := [⟨146, true, (45987/200000)⟩, ⟨135, false, (103551/125000)⟩, ⟨134, false, (341643/500000)⟩, ⟨234, true, (13673/100000)⟩, ⟨47, false, (10503/31250)⟩, ⟨29, true, (157873/1000000)⟩, ⟨59, true, (146011/1000000)⟩, ⟨568, true, (185451/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 49, 109, 112, 26, 45, 70], ⟨467, true, (134169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 50, 110, 113, 68, 16, 33], ⟨167, true, (185261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [90, 12, 53, 113, 90], ⟨56, false, (12079/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [91, 13, 54, 114, 42, 105, 99], ⟨468, true, (127363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [92, 104, 47, 25, 43, 106, 100], ⟨478, true, (101779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 45, 114, 116, 64, 23], ⟨56, true, (50367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 46, 115, 117, 94, 54], ⟨356, false, (8407/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 47, 116, 118, 59, 108, 15], ⟨156, true, (120931/500000)⟩⟩]
def state76 : List Endpoint := [⟨156, true, (120931/500000)⟩, ⟨356, false, (8407/15625)⟩, ⟨56, true, (50367/250000)⟩, ⟨478, true, (101779/1000000)⟩, ⟨468, true, (127363/1000000)⟩, ⟨56, false, (12079/31250)⟩, ⟨167, true, (185261/1000000)⟩, ⟨467, true, (134169/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [68, 42, 112, 113, 23, 46], ⟨126, true, (94501/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [69, 43, 113, 114, 70, 21], ⟨268, true, (65317/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 102, 37, 110, 69, 4], ⟨57, true, (40399/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 103, 38, 111, 67, 63, 80], ⟨17, true, (32189/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 104, 39, 112, 32, 96, 121], ⟨78, false, (90179/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 105, 40, 113, 114, 5], ⟨157, true, (8179/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [7, 106, 41, 114, 62, 21], ⟨578, true, (9377/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [90, 1, 109, 112, 45, 9, 84], ⟨67, true, (133981/1000000)⟩⟩]
def state77 : List Endpoint := [⟨67, true, (133981/1000000)⟩, ⟨578, true, (9377/100000)⟩, ⟨157, true, (8179/62500)⟩, ⟨78, false, (90179/200000)⟩, ⟨17, true, (32189/200000)⟩, ⟨57, true, (40399/250000)⟩, ⟨268, true, (65317/500000)⟩, ⟨126, true, (94501/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨67, true, (133981/1000000)⟩, ⟨578, true, (9377/100000)⟩, ⟨157, true, (8179/62500)⟩, ⟨78, false, (90179/200000)⟩, ⟨17, true, (32189/200000)⟩, ⟨57, true, (40399/250000)⟩, ⟨268, true, (65317/500000)⟩, ⟨126, true, (94501/1000000)⟩, ⟨156, true, (120931/500000)⟩, ⟨356, false, (8407/15625)⟩, ⟨478, true, (101779/1000000)⟩, ⟨468, true, (127363/1000000)⟩, ⟨56, false, (12079/31250)⟩, ⟨167, true, (185261/1000000)⟩, ⟨467, true, (134169/1000000)⟩, ⟨146, true, (45987/200000)⟩, ⟨135, false, (103551/125000)⟩, ⟨134, false, (341643/500000)⟩, ⟨234, true, (13673/100000)⟩, ⟨47, false, (10503/31250)⟩, ⟨29, true, (157873/1000000)⟩, ⟨59, true, (146011/1000000)⟩, ⟨568, true, (185451/500000)⟩, ⟨149, true, (343867/1000000)⟩, ⟨356, true, (22751/62500)⟩, ⟨349, true, (350519/1000000)⟩, ⟨289, true, (487073/1000000)⟩, ⟨279, true, (174327/500000)⟩, ⟨128, true, (55813/125000)⟩, ⟨259, true, (200717/500000)⟩, ⟨235, true, (210023/500000)⟩, ⟨58, true, (19693/40000)⟩, ⟨39, true, (410779/1000000)⟩, ⟨38, true, (362629/1000000)⟩, ⟨689, true, (263799/1000000)⟩, ⟨168, true, (44381/200000)⟩, ⟨139, true, (15127/62500)⟩, ⟨347, true, (164519/1000000)⟩, ⟨47, true, (36293/250000)⟩, ⟨367, true, (5563/31250)⟩, ⟨179, true, (157867/1000000)⟩, ⟨89, true, (365167/1000000)⟩, ⟨345, true, (21449/125000)⟩, ⟨129, true, (30841/200000)⟩, ⟨48, true, (21579/125000)⟩, ⟨489, true, (113369/1000000)⟩, ⟨248, true, (13439/125000)⟩, ⟨15, true, (144751/1000000)⟩, ⟨18, true, (30103/125000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 47, 49, 52, 54, 55, 62, 63, 68, 69, 72, 85, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 2, 71, 74, 44, 31, 48], ⟨78, true, (119301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 3, 72, 75, 12, 23, 36], ⟨678, true, (92431/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [53, 42, 72, 73, 48, 30, 28], ⟨278, true, (120523/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [54, 43, 73, 74, 61, 46], ⟨279, false, (517531/1000000)⟩⟩, ⟨.polynomial 58, [4, 73], ⟨35, true, (733831/1000000)⟩⟩, ⟨.polynomial 59, [87, 19], ⟨249, true, (734019/1000000)⟩⟩, ⟨.polynomial 60, [95, 6, 88], ⟨27, true, (319981/1000000)⟩⟩, ⟨.polynomial 88, [95, 7, 46], ⟨37, true, (404997/1000000)⟩⟩]
def state78 : List Endpoint := [⟨37, true, (404997/1000000)⟩, ⟨27, true, (319981/1000000)⟩, ⟨249, true, (734019/1000000)⟩, ⟨35, true, (733831/1000000)⟩, ⟨279, false, (517531/1000000)⟩, ⟨278, true, (120523/500000)⟩, ⟨678, true, (92431/500000)⟩, ⟨78, true, (119301/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [13, 7, 9], ⟨58, true, (30873/62500)⟩⟩, ⟨.polynomial 64, [93, 16, 17], ⟨125, true, (429363/1000000)⟩⟩, ⟨.polynomial 65, [93, 7, 11], ⟨258, true, (53477/125000)⟩⟩, ⟨.polynomial 67, [18, 93, 24], ⟨127, true, (186381/500000)⟩⟩, ⟨.polynomial 90, [18, 93, 46], ⟨289, true, (487433/1000000)⟩⟩, ⟨.polynomial 71, [87, 84, 15], ⟨145, true, (4951/15625)⟩⟩, ⟨.polynomial 73, [83, 15, 12], ⟨568, true, (23227/62500)⟩⟩, ⟨.polynomial 0, [64, 6, 48, 62, 80], ⟨18, true, (241947/1000000)⟩⟩]
def state79 : List Endpoint := [⟨18, true, (241947/1000000)⟩, ⟨568, true, (23227/62500)⟩, ⟨145, true, (4951/15625)⟩, ⟨289, true, (487433/1000000)⟩, ⟨127, true, (186381/500000)⟩, ⟨258, true, (53477/125000)⟩, ⟨125, true, (429363/1000000)⟩, ⟨58, true, (30873/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 1, [11, 103, 65, 37, 79], ⟨15, true, (2266/15625)⟩⟩, ⟨.polynomial 2, [12, 103, 105, 8, 81], ⟨56, true, (100901/500000)⟩⟩, ⟨.polynomial 94, [6, 99, 61, 100, 14], ⟨126, true, (18939/200000)⟩⟩, ⟨.polynomial 91, [101, 6, 100, 16, 15], ⟨268, true, (130907/1000000)⟩⟩, ⟨.polynomial 4, [15, 99, 53, 62, 86], ⟨358, true, (431/2500)⟩⟩, ⟨.polynomial 5, [39, 66, 15, 100, 76], ⟨248, true, (5379/50000)⟩⟩, ⟨.polynomial 6, [0, 94, 16, 95, 82], ⟨489, true, (14179/125000)⟩⟩, ⟨.polynomial 7, [108, 93, 17, 94, 74], ⟨247, true, (28733/125000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (28733/125000)⟩, ⟨489, true, (14179/125000)⟩, ⟨248, true, (5379/50000)⟩, ⟨358, true, (431/2500)⟩, ⟨268, true, (130907/1000000)⟩, ⟨126, true, (18939/200000)⟩, ⟨56, true, (100901/500000)⟩, ⟨15, true, (2266/15625)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 8, [104, 97, 103, 10, 80], ⟨148, true, (149493/1000000)⟩⟩, ⟨.polynomial 10, [20, 94, 7, 102, 34], ⟨57, true, (161721/1000000)⟩⟩, ⟨.polynomial 95, [103, 11, 5, 95, 35], ⟨578, true, (47017/500000)⟩⟩, ⟨.polynomial 12, [76, 50, 114, 107, 80], ⟨14, true, (231819/1000000)⟩⟩, ⟨.polynomial 84, [116, 13, 114, 52, 40], ⟨368, true, (176999/1000000)⟩⟩, ⟨.polynomial 13, [62, 102, 20, 108, 83], ⟨48, true, (86593/500000)⟩⟩, ⟨.polynomial 14, [50, 53, 117, 24, 92], ⟨129, true, (77293/500000)⟩⟩, ⟨.polynomial 18, [104, 23, 10, 69, 110, 5, 34], ⟨345, true, (34479/200000)⟩⟩]
def state81 : List Endpoint := [⟨345, true, (34479/200000)⟩, ⟨129, true, (77293/500000)⟩, ⟨48, true, (86593/500000)⟩, ⟨368, true, (176999/1000000)⟩, ⟨14, true, (231819/1000000)⟩, ⟨578, true, (47017/500000)⟩, ⟨57, true, (161721/1000000)⟩, ⟨148, true, (149493/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 77, [116, 73, 113, 23, 61, 118, 99], ⟨569, true, (108317/500000)⟩⟩, ⟨.polynomial 19, [115, 74, 60, 119, 114, 32, 100], ⟨679, true, (163677/1000000)⟩⟩, ⟨.polynomial 98, [57, 67, 70, 4, 59, 18, 51], ⟨89, true, (91989/250000)⟩⟩, ⟨.polynomial 22, [106, 24, 45, 25, 10, 118, 95], ⟨178, true, (17643/125000)⟩⟩, ⟨.polynomial 23, [107, 65, 106, 26, 59, 119, 96], ⟨179, true, (39581/250000)⟩⟩, ⟨.polynomial 24, [48, 57, 123, 31, 7, 118, 94], ⟨46, true, (30047/250000)⟩⟩, ⟨.polynomial 29, [62, 109, 107, 118, 115, 53, 90], ⟨367, true, (89047/500000)⟩⟩, ⟨.polynomial 31, [34, 110, 22, 76, 88, 113, 55], ⟨47, true, (72819/500000)⟩⟩]
def state82 : List Endpoint := [⟨47, true, (72819/500000)⟩, ⟨367, true, (89047/500000)⟩, ⟨46, true, (30047/250000)⟩, ⟨179, true, (39581/250000)⟩, ⟨178, true, (17643/125000)⟩, ⟨89, true, (91989/250000)⟩, ⟨679, true, (163677/1000000)⟩, ⟨569, true, (108317/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨47, true, (72819/500000)⟩, ⟨367, true, (89047/500000)⟩, ⟨46, true, (30047/250000)⟩, ⟨179, true, (39581/250000)⟩, ⟨178, true, (17643/125000)⟩, ⟨89, true, (91989/250000)⟩, ⟨679, true, (163677/1000000)⟩, ⟨569, true, (108317/500000)⟩, ⟨345, true, (34479/200000)⟩, ⟨129, true, (77293/500000)⟩, ⟨48, true, (86593/500000)⟩, ⟨368, true, (176999/1000000)⟩, ⟨14, true, (231819/1000000)⟩, ⟨578, true, (47017/500000)⟩, ⟨57, true, (161721/1000000)⟩, ⟨148, true, (149493/1000000)⟩, ⟨247, true, (28733/125000)⟩, ⟨489, true, (14179/125000)⟩, ⟨248, true, (5379/50000)⟩, ⟨358, true, (431/2500)⟩, ⟨268, true, (130907/1000000)⟩, ⟨126, true, (18939/200000)⟩, ⟨56, true, (100901/500000)⟩, ⟨15, true, (2266/15625)⟩, ⟨18, true, (241947/1000000)⟩, ⟨568, true, (23227/62500)⟩, ⟨145, true, (4951/15625)⟩, ⟨27, true, (319981/1000000)⟩, ⟨249, true, (734019/1000000)⟩, ⟨35, true, (733831/1000000)⟩, ⟨279, false, (517531/1000000)⟩, ⟨278, true, (120523/500000)⟩, ⟨678, true, (92431/500000)⟩, ⟨78, true, (119301/500000)⟩, ⟨67, true, (133981/1000000)⟩, ⟨157, true, (8179/62500)⟩, ⟨17, true, (32189/200000)⟩, ⟨478, true, (101779/1000000)⟩, ⟨468, true, (127363/1000000)⟩, ⟨167, true, (185261/1000000)⟩, ⟨234, true, (13673/100000)⟩, ⟨47, false, (10503/31250)⟩, ⟨149, true, (343867/1000000)⟩, ⟨235, true, (210023/500000)⟩, ⟨39, true, (410779/1000000)⟩, ⟨38, true, (362629/1000000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨25, false, (4068185647/6250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 50, 51, 53, 58, 59, 63, 70, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 78, [29, 37, 19, 0, 45, 70, 58], ⟨347, true, (82473/500000)⟩⟩, ⟨.polynomial 96, [47, 68, 84, 0, 45, 69, 42], ⟨139, true, (24423/100000)⟩⟩, ⟨.polynomial 34, [76, 84, 25, 13, 48, 27, 64], ⟨168, true, (111223/500000)⟩⟩, ⟨.polynomial 35, [45, 23, 12, 41, 31, 0, 59], ⟨689, true, (264859/1000000)⟩⟩, ⟨.polynomial 85, [88, 38, 5], ⟨37, true, (16203/40000)⟩⟩, ⟨.polynomial 38, [89, 87, 16], ⟨38, true, (362999/1000000)⟩⟩, ⟨.polynomial 39, [20, 39, 19], ⟨58, true, (494357/1000000)⟩⟩, ⟨.polynomial 44, [87, 84, 14], ⟨259, true, (201317/500000)⟩⟩]
def state83 : List Endpoint := [⟨259, true, (201317/500000)⟩, ⟨58, true, (494357/1000000)⟩, ⟨38, true, (362999/1000000)⟩, ⟨37, true, (16203/40000)⟩, ⟨689, true, (264859/1000000)⟩, ⟨168, true, (111223/500000)⟩, ⟨139, true, (24423/100000)⟩, ⟨347, true, (82473/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 45, [29, 86, 47], ⟨127, true, (93239/250000)⟩⟩, ⟨.polynomial 46, [30, 29, 6], ⟨128, true, (28003/62500)⟩⟩, ⟨.polynomial 47, [88, 87, 16], ⟨279, true, (349677/1000000)⟩⟩, ⟨.polynomial 48, [31, 88, 7], ⟨289, true, (244383/500000)⟩⟩, ⟨.polynomial 49, [11, 83, 79], ⟨349, true, (175473/500000)⟩⟩, ⟨.polynomial 50, [86, 14, 79], ⟨356, true, (182047/500000)⟩⟩, ⟨.polynomial 51, [82, 81, 17], ⟨149, true, (86081/250000)⟩⟩, ⟨.polynomial 52, [50, 28, 19], ⟨158, true, (183021/500000)⟩⟩]
def state84 : List Endpoint := [⟨158, true, (183021/500000)⟩, ⟨149, true, (86081/250000)⟩, ⟨356, true, (182047/500000)⟩, ⟨349, true, (175473/500000)⟩, ⟨289, true, (244383/500000)⟩, ⟨279, true, (349677/1000000)⟩, ⟨128, true, (28003/62500)⟩, ⟨127, true, (93239/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 53, [82, 29, 48], ⟨568, true, (46487/125000)⟩⟩, ⟨.polynomial 54, [9, 82], ⟨59, true, (146447/1000000)⟩⟩, ⟨.polynomial 55, [45, 48], ⟨29, true, (19763/125000)⟩⟩, ⟨.polynomial 97, [45], ⟨134, false, (10674/15625)⟩⟩, ⟨.polynomial 86, [28], ⟨135, false, (165521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 41, 103, 106, 33, 102, 36], ⟨146, true, (230139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 42, 104, 107, 22, 38, 59], ⟨467, true, (84/625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 43, 105, 108, 59, 14, 27], ⟨167, true, (185771/1000000)⟩⟩]
def state85 : List Endpoint := [⟨167, true, (185771/1000000)⟩, ⟨467, true, (84/625)⟩, ⟨146, true, (230139/1000000)⟩, ⟨135, false, (165521/200000)⟩, ⟨134, false, (10674/15625)⟩, ⟨29, true, (19763/125000)⟩, ⟨59, true, (146447/1000000)⟩, ⟨568, true, (46487/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [86, 10, 46, 108, 86], ⟨56, false, (7729/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [87, 11, 47, 109, 35, 100, 94], ⟨468, true, (12761/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 99, 40, 21, 36, 101, 95], ⟨478, true, (1273/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 38, 109, 111, 56, 20], ⟨56, true, (100933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 39, 110, 112, 90, 47], ⟨356, false, (537917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 40, 111, 113, 52, 103, 13], ⟨156, true, (242201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [85, 97, 19, 46, 85], ⟨247, false, (213301/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [61, 37, 108, 109, 22, 40], ⟨126, true, (47399/500000)⟩⟩]
def state86 : List Endpoint := [⟨126, true, (47399/500000)⟩, ⟨247, false, (213301/500000)⟩, ⟨156, true, (242201/1000000)⟩, ⟨356, false, (537917/1000000)⟩, ⟨56, true, (100933/500000)⟩, ⟨478, true, (1273/12500)⟩, ⟨468, true, (12761/100000)⟩, ⟨56, false, (7729/20000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨126, true, (47399/500000)⟩, ⟨247, false, (213301/500000)⟩, ⟨156, true, (242201/1000000)⟩, ⟨356, false, (537917/1000000)⟩, ⟨56, true, (100933/500000)⟩, ⟨478, true, (1273/12500)⟩, ⟨468, true, (12761/100000)⟩, ⟨56, false, (7729/20000)⟩, ⟨167, true, (185771/1000000)⟩, ⟨467, true, (84/625)⟩, ⟨146, true, (230139/1000000)⟩, ⟨135, false, (165521/200000)⟩, ⟨134, false, (10674/15625)⟩, ⟨29, true, (19763/125000)⟩, ⟨59, true, (146447/1000000)⟩, ⟨568, true, (46487/125000)⟩, ⟨149, true, (86081/250000)⟩, ⟨356, true, (182047/500000)⟩, ⟨349, true, (175473/500000)⟩, ⟨289, true, (244383/500000)⟩, ⟨279, true, (349677/1000000)⟩, ⟨128, true, (28003/62500)⟩, ⟨259, true, (201317/500000)⟩, ⟨58, true, (494357/1000000)⟩, ⟨38, true, (362999/1000000)⟩, ⟨689, true, (264859/1000000)⟩, ⟨168, true, (111223/500000)⟩, ⟨139, true, (24423/100000)⟩, ⟨347, true, (82473/500000)⟩, ⟨47, true, (72819/500000)⟩, ⟨367, true, (89047/500000)⟩, ⟨46, true, (30047/250000)⟩, ⟨179, true, (39581/250000)⟩, ⟨89, true, (91989/250000)⟩, ⟨679, true, (163677/1000000)⟩, ⟨345, true, (34479/200000)⟩, ⟨129, true, (77293/500000)⟩, ⟨48, true, (86593/500000)⟩, ⟨489, true, (14179/125000)⟩, ⟨248, true, (5379/50000)⟩, ⟨358, true, (431/2500)⟩, ⟨15, true, (2266/15625)⟩, ⟨18, true, (241947/1000000)⟩, ⟨35, true, (733831/1000000)⟩, ⟨279, false, (517531/1000000)⟩, ⟨278, true, (120523/500000)⟩, ⟨234, true, (13673/100000)⟩, ⟨235, true, (210023/500000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨139, false, (637054823379/1000000000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨349, false, (77862177143/100000000000)⟩, ⟨345, false, (479052392857/1000000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (50592587671/62500000000)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨39, false, (389789863513/500000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 49, 50, 51, 55, 56, 61, 62, 63, 72, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [44, 34, 77, 78, 45, 19], ⟨268, true, (65573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 68, 31, 74, 44, 5], ⟨57, true, (161771/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 69, 32, 75, 26, 62, 84], ⟨78, false, (56343/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 70, 33, 76, 77, 5], ⟨157, true, (65477/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [7, 71, 34, 77, 44, 19], ⟨578, true, (47051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 1, 74, 76, 36, 9, 54], ⟨67, true, (134201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 2, 75, 77, 43, 29, 48], ⟨78, true, (14969/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 3, 76, 78, 13, 22, 33], ⟨678, true, (92643/500000)⟩⟩]
def state87 : List Endpoint := [⟨678, true, (92643/500000)⟩, ⟨78, true, (14969/62500)⟩, ⟨67, true, (134201/1000000)⟩, ⟨578, true, (47051/500000)⟩, ⟨157, true, (65477/500000)⟩, ⟨78, false, (56343/125000)⟩, ⟨57, true, (161771/1000000)⟩, ⟨268, true, (65573/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [58, 40, 76, 77, 47, 29, 27], ⟨278, true, (241691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [59, 41, 77, 78, 66, 45], ⟨279, false, (25873/50000)⟩⟩, ⟨.polynomial 58, [4, 77], ⟨35, true, (734051/1000000)⟩⟩, ⟨.polynomial 59, [89, 20], ⟨249, true, (2937/4000)⟩⟩, ⟨.polynomial 88, [96, 6, 42], ⟨37, true, (81059/200000)⟩⟩, ⟨.polynomial 63, [11, 6, 8], ⟨58, true, (495377/1000000)⟩⟩, ⟨.polynomial 64, [94, 14, 16], ⟨125, true, (429999/1000000)⟩⟩, ⟨.polynomial 67, [15, 93, 23], ⟨127, true, (373569/1000000)⟩⟩]
def state88 : List Endpoint := [⟨127, true, (373569/1000000)⟩, ⟨125, true, (429999/1000000)⟩, ⟨58, true, (495377/1000000)⟩, ⟨37, true, (81059/200000)⟩, ⟨249, true, (2937/4000)⟩, ⟨35, true, (734051/1000000)⟩, ⟨279, false, (25873/50000)⟩, ⟨278, true, (241691/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 90, [15, 93, 41], ⟨289, true, (97801/200000)⟩⟩, ⟨.polynomial 71, [88, 86, 13], ⟨145, true, (158477/500000)⟩⟩, ⟨.polynomial 73, [85, 13, 10], ⟨568, true, (93097/250000)⟩⟩, ⟨.polynomial 0, [67, 5, 43, 60, 83], ⟨18, true, (3033/12500)⟩⟩, ⟨.polynomial 1, [9, 103, 68, 34, 82], ⟨15, true, (72611/500000)⟩⟩, ⟨.polynomial 2, [10, 103, 105, 7, 84], ⟨56, true, (202069/1000000)⟩⟩, ⟨.polynomial 94, [6, 99, 58, 100, 12], ⟨126, true, (47461/500000)⟩⟩, ⟨.polynomial 91, [101, 6, 100, 14, 13], ⟨268, true, (131323/1000000)⟩⟩]
def state89 : List Endpoint := [⟨268, true, (131323/1000000)⟩, ⟨126, true, (47461/500000)⟩, ⟨56, true, (202069/1000000)⟩, ⟨15, true, (72611/500000)⟩, ⟨18, true, (3033/12500)⟩, ⟨568, true, (93097/250000)⟩, ⟨145, true, (158477/500000)⟩, ⟨289, true, (97801/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 4, [13, 99, 48, 59, 89], ⟨358, true, (5403/31250)⟩⟩, ⟨.polynomial 5, [71, 63, 13, 100, 79], ⟨248, true, (107619/1000000)⟩⟩, ⟨.polynomial 7, [107, 94, 14, 95, 76], ⟨247, true, (229907/1000000)⟩⟩, ⟨.polynomial 8, [103, 97, 102, 9, 82], ⟨148, true, (14951/100000)⟩⟩, ⟨.polynomial 10, [17, 95, 6, 101, 31], ⟨57, true, (40461/250000)⟩⟩, ⟨.polynomial 95, [102, 10, 4, 96, 32], ⟨578, true, (94273/1000000)⟩⟩, ⟨.polynomial 12, [78, 46, 113, 106, 82], ⟨14, true, (232039/1000000)⟩⟩, ⟨.polynomial 84, [115, 12, 113, 48, 38], ⟨368, true, (35447/200000)⟩⟩]
def state90 : List Endpoint := [⟨368, true, (35447/200000)⟩, ⟨14, true, (232039/1000000)⟩, ⟨578, true, (94273/1000000)⟩, ⟨57, true, (40461/250000)⟩, ⟨148, true, (14951/100000)⟩, ⟨247, true, (229907/1000000)⟩, ⟨248, true, (107619/1000000)⟩, ⟨358, true, (5403/31250)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨368, true, (35447/200000)⟩, ⟨14, true, (232039/1000000)⟩, ⟨578, true, (94273/1000000)⟩, ⟨57, true, (40461/250000)⟩, ⟨148, true, (14951/100000)⟩, ⟨247, true, (229907/1000000)⟩, ⟨248, true, (107619/1000000)⟩, ⟨358, true, (5403/31250)⟩, ⟨268, true, (131323/1000000)⟩, ⟨126, true, (47461/500000)⟩, ⟨56, true, (202069/1000000)⟩, ⟨15, true, (72611/500000)⟩, ⟨18, true, (3033/12500)⟩, ⟨568, true, (93097/250000)⟩, ⟨127, true, (373569/1000000)⟩, ⟨125, true, (429999/1000000)⟩, ⟨58, true, (495377/1000000)⟩, ⟨37, true, (81059/200000)⟩, ⟨249, true, (2937/4000)⟩, ⟨35, true, (734051/1000000)⟩, ⟨279, false, (25873/50000)⟩, ⟨278, true, (241691/1000000)⟩, ⟨678, true, (92643/500000)⟩, ⟨78, true, (14969/62500)⟩, ⟨157, true, (65477/500000)⟩, ⟨78, false, (56343/125000)⟩, ⟨247, false, (213301/500000)⟩, ⟨478, true, (1273/12500)⟩, ⟨468, true, (12761/100000)⟩, ⟨167, true, (185771/1000000)⟩, ⟨146, true, (230139/1000000)⟩, ⟨135, false, (165521/200000)⟩, ⟨134, false, (10674/15625)⟩, ⟨29, true, (19763/125000)⟩, ⟨149, true, (86081/250000)⟩, ⟨356, true, (182047/500000)⟩, ⟨349, true, (175473/500000)⟩, ⟨279, true, (349677/1000000)⟩, ⟨259, true, (201317/500000)⟩, ⟨38, true, (362999/1000000)⟩, ⟨139, true, (24423/100000)⟩, ⟨347, true, (82473/500000)⟩, ⟨47, true, (72819/500000)⟩, ⟨89, true, (91989/250000)⟩, ⟨235, true, (210023/500000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨358, false, (25299242511/55000000000)⟩, ⟨289, false, (869279/1000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (158553888251/200000000000)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 33, 37, 38, 40, 42, 43, 44, 45, 48, 49, 50, 52, 54, 56, 59, 60, 61, 65, 79, 80, 81, 82, 83, 85, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 99, [14, 27, 21, 61, 26], ⟨178, true, (35467/250000)⟩⟩, ⟨.polynomial 13, [40, 63, 17, 68, 50], ⟨48, true, (86773/500000)⟩⟩, ⟨.polynomial 14, [35, 36, 77, 20, 56], ⟨129, true, (38701/250000)⟩⟩, ⟨.polynomial 18, [65, 20, 10, 45, 70, 6, 28], ⟨345, true, (86439/500000)⟩⟩, ⟨.polynomial 77, [76, 47, 73, 20, 42, 78, 62], ⟨569, true, (217561/1000000)⟩⟩, ⟨.polynomial 19, [75, 48, 42, 79, 74, 28, 63], ⟨679, true, (20561/125000)⟩⟩, ⟨.polynomial 98, [40, 45, 46, 4, 42, 18, 38], ⟨89, true, (369659/1000000)⟩⟩, ⟨.polynomial 23, [68, 45, 67, 22, 41, 78, 60], ⟨179, true, (158633/1000000)⟩⟩]
def state91 : List Endpoint := [⟨179, true, (158633/1000000)⟩, ⟨89, true, (369659/1000000)⟩, ⟨679, true, (20561/125000)⟩, ⟨569, true, (217561/1000000)⟩, ⟨345, true, (86439/500000)⟩, ⟨129, true, (38701/250000)⟩, ⟨48, true, (86773/500000)⟩, ⟨178, true, (35467/250000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 24, [36, 41, 82, 26, 6, 77, 58], ⟨46, true, (12033/100000)⟩⟩, ⟨.polynomial 29, [44, 70, 68, 77, 74, 39, 57], ⟨367, true, (89071/500000)⟩⟩, ⟨.polynomial 31, [29, 71, 21, 51, 55, 73, 41], ⟨47, true, (72959/500000)⟩⟩, ⟨.polynomial 34, [77, 85, 22, 11, 56, 24, 67], ⟨168, true, (55701/250000)⟩⟩, ⟨.polynomial 35, [46, 20, 9, 40, 30, 0, 64], ⟨689, true, (4149/15625)⟩⟩, ⟨.polynomial 38, [89, 87, 13], ⟨38, true, (72647/200000)⟩⟩, ⟨.polynomial 39, [17, 37, 16], ⟨58, true, (495621/1000000)⟩⟩, ⟨.polynomial 44, [87, 84, 10], ⟨259, true, (403561/1000000)⟩⟩]
def state92 : List Endpoint := [⟨259, true, (403561/1000000)⟩, ⟨58, true, (495621/1000000)⟩, ⟨38, true, (72647/200000)⟩, ⟨689, true, (4149/15625)⟩, ⟨168, true, (55701/250000)⟩, ⟨47, true, (72959/500000)⟩, ⟨367, true, (89071/500000)⟩, ⟨46, true, (12033/100000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 45, [25, 86, 45], ⟨127, true, (373693/1000000)⟩⟩, ⟨.polynomial 46, [26, 25, 5], ⟨128, true, (449049/1000000)⟩⟩, ⟨.polynomial 47, [88, 87, 12], ⟨279, true, (43811/125000)⟩⟩, ⟨.polynomial 48, [27, 88, 6], ⟨289, true, (489859/1000000)⟩⟩, ⟨.polynomial 50, [85, 10, 79], ⟨356, true, (182071/500000)⟩⟩, ⟨.polynomial 51, [82, 81, 13], ⟨149, true, (344633/1000000)⟩⟩, ⟨.polynomial 52, [46, 24, 21], ⟨158, true, (73419/200000)⟩⟩, ⟨.polynomial 53, [82, 25, 45], ⟨568, true, (372559/1000000)⟩⟩]
def state93 : List Endpoint := [⟨568, true, (372559/1000000)⟩, ⟨158, true, (73419/200000)⟩, ⟨149, true, (344633/1000000)⟩, ⟨356, true, (182071/500000)⟩, ⟨289, true, (489859/1000000)⟩, ⟨279, true, (43811/125000)⟩, ⟨128, true, (449049/1000000)⟩, ⟨127, true, (373693/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨568, true, (372559/1000000)⟩, ⟨158, true, (73419/200000)⟩, ⟨149, true, (344633/1000000)⟩, ⟨356, true, (182071/500000)⟩, ⟨289, true, (489859/1000000)⟩, ⟨279, true, (43811/125000)⟩, ⟨128, true, (449049/1000000)⟩, ⟨127, true, (373693/1000000)⟩, ⟨259, true, (403561/1000000)⟩, ⟨58, true, (495621/1000000)⟩, ⟨38, true, (72647/200000)⟩, ⟨689, true, (4149/15625)⟩, ⟨168, true, (55701/250000)⟩, ⟨47, true, (72959/500000)⟩, ⟨367, true, (89071/500000)⟩, ⟨46, true, (12033/100000)⟩, ⟨179, true, (158633/1000000)⟩, ⟨89, true, (369659/1000000)⟩, ⟨679, true, (20561/125000)⟩, ⟨345, true, (86439/500000)⟩, ⟨129, true, (38701/250000)⟩, ⟨48, true, (86773/500000)⟩, ⟨368, true, (35447/200000)⟩, ⟨14, true, (232039/1000000)⟩, ⟨148, true, (14951/100000)⟩, ⟨247, true, (229907/1000000)⟩, ⟨248, true, (107619/1000000)⟩, ⟨358, true, (5403/31250)⟩, ⟨268, true, (131323/1000000)⟩, ⟨56, true, (202069/1000000)⟩, ⟨15, true, (72611/500000)⟩, ⟨18, true, (3033/12500)⟩, ⟨35, true, (734051/1000000)⟩, ⟨279, false, (25873/50000)⟩, ⟨278, true, (241691/1000000)⟩, ⟨478, true, (1273/12500)⟩, ⟨235, true, (210023/500000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨249, false, (869279/1000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (515249584301/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 43, 44, 45, 51, 68, 69, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [47, 28, 63, 66, 23, 62, 24], ⟨146, true, (115133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 29, 64, 67, 14, 26, 36], ⟨467, true, (26909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [47, 5, 31, 67, 47], ⟨56, false, (193201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 6, 32, 68, 24, 59, 54], ⟨468, true, (12777/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [48, 26, 67, 69, 36, 13], ⟨56, true, (202109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [49, 27, 68, 70, 50, 32], ⟨356, false, (134459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [50, 28, 69, 71, 36, 61, 7], ⟨156, true, (242507/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [40, 25, 65, 66, 14, 27], ⟨126, true, (94983/1000000)⟩⟩]
def state94 : List Endpoint := [⟨126, true, (94983/1000000)⟩, ⟨156, true, (242507/1000000)⟩, ⟨356, false, (134459/250000)⟩, ⟨56, true, (202109/1000000)⟩, ⟨468, true, (12777/100000)⟩, ⟨56, false, (193201/500000)⟩, ⟨467, true, (26909/200000)⟩, ⟨146, true, (115133/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [41, 26, 66, 67, 42, 12], ⟨268, true, (131477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 57, 23, 63, 41, 4], ⟨57, true, (40469/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 58, 24, 64, 65, 3], ⟨157, true, (131027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [5, 59, 25, 65, 38, 11], ⟨578, true, (94317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 1, 62, 64, 27, 7, 50], ⟨67, true, (2099/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 2, 63, 65, 34, 22, 44], ⟨78, true, (120037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 3, 64, 66, 10, 14, 26], ⟨678, true, (92783/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [54, 31, 64, 65, 41, 21, 19], ⟨278, true, (30263/125000)⟩⟩]
def state95 : List Endpoint := [⟨278, true, (30263/125000)⟩, ⟨678, true, (92783/500000)⟩, ⟨78, true, (120037/500000)⟩, ⟨67, true, (2099/15625)⟩, ⟨578, true, (94317/1000000)⟩, ⟨157, true, (131027/1000000)⟩, ⟨57, true, (40469/250000)⟩, ⟨268, true, (131477/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [55, 32, 65, 66, 57, 36], ⟨279, false, (25871/50000)⟩⟩, ⟨.polynomial 58, [4, 65], ⟨35, true, (367093/500000)⟩⟩, ⟨.polynomial 59, [77, 16], ⟨249, true, (146879/200000)⟩⟩, ⟨.polynomial 63, [9, 5, 7], ⟨58, true, (496267/1000000)⟩⟩, ⟨.polynomial 64, [81, 12, 13], ⟨125, true, (43049/100000)⟩⟩, ⟨.polynomial 90, [12, 79, 32], ⟨289, true, (490013/1000000)⟩⟩, ⟨.polynomial 71, [74, 72, 11], ⟨145, true, (317027/1000000)⟩⟩, ⟨.polynomial 73, [71, 11, 8], ⟨568, true, (372883/1000000)⟩⟩]
def state96 : List Endpoint := [⟨568, true, (372883/1000000)⟩, ⟨145, true, (317027/1000000)⟩, ⟨289, true, (490013/1000000)⟩, ⟨125, true, (43049/100000)⟩, ⟨58, true, (496267/1000000)⟩, ⟨249, true, (146879/200000)⟩, ⟨35, true, (367093/500000)⟩, ⟨279, false, (25871/50000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨568, true, (372883/1000000)⟩, ⟨145, true, (317027/1000000)⟩, ⟨289, true, (490013/1000000)⟩, ⟨125, true, (43049/100000)⟩, ⟨58, true, (496267/1000000)⟩, ⟨249, true, (146879/200000)⟩, ⟨35, true, (367093/500000)⟩, ⟨279, false, (25871/50000)⟩, ⟨278, true, (30263/125000)⟩, ⟨78, true, (120037/500000)⟩, ⟨356, false, (134459/250000)⟩, ⟨56, false, (193201/500000)⟩, ⟨146, true, (115133/500000)⟩, ⟨149, true, (344633/1000000)⟩, ⟨356, true, (182071/500000)⟩, ⟨279, true, (43811/125000)⟩, ⟨259, true, (403561/1000000)⟩, ⟨38, true, (72647/200000)⟩, ⟨89, true, (369659/1000000)⟩, ⟨345, true, (86439/500000)⟩, ⟨235, true, (210023/500000)⟩, ⟨13, true, (306907/1000000)⟩, ⟨16, true, (120907/1000000)⟩, ⟨149, false, (250217041797/500000000000)⟩, ⟨145, false, (34175637141/62500000000)⟩, ⟨124, false, (430384600733/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1215646237/2148437500)⟩, ⟨35, false, (105443/125000)⟩, ⟨34, false, (94598397517/125000000000)⟩, ⟨28, false, (4650562957/8593750000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28324362859/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (62860683137/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 18, 21, 23, 26, 27, 29, 32, 34, 41, 43, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 2, [6, 44, 46, 4, 27], ⟨56, true, (101119/500000)⟩⟩, ⟨.polynomial 91, [41, 3, 40, 9, 8], ⟨268, true, (131589/1000000)⟩⟩, ⟨.polynomial 4, [8, 39, 19, 21, 31], ⟨358, true, (86599/500000)⟩⟩, ⟨.polynomial 7, [46, 35, 8, 36, 26], ⟨247, true, (114967/500000)⟩⟩, ⟨.polynomial 10, [10, 35, 3, 40, 14], ⟨57, true, (161921/1000000)⟩⟩, ⟨.polynomial 95, [41, 5, 2, 36, 15], ⟨578, true, (3777/40000)⟩⟩, ⟨.polynomial 84, [52, 6, 50, 20, 17], ⟨368, true, (44347/250000)⟩⟩, ⟨.polynomial 77, [49, 25, 46, 11, 23, 51, 37], ⟨569, true, (109083/500000)⟩⟩]
def state97 : List Endpoint := [⟨569, true, (109083/500000)⟩, ⟨368, true, (44347/250000)⟩, ⟨578, true, (3777/40000)⟩, ⟨57, true, (161921/1000000)⟩, ⟨247, true, (114967/500000)⟩, ⟨358, true, (86599/500000)⟩, ⟨268, true, (131589/1000000)⟩, ⟨56, true, (101119/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 19, [48, 26, 23, 52, 47, 17, 38], ⟨679, true, (82509/500000)⟩⟩, ⟨.polynomial 23, [42, 25, 41, 12, 22, 50, 35], ⟨179, true, (79433/500000)⟩⟩, ⟨.polynomial 29, [24, 43, 41, 48, 46, 22, 34], ⟨367, true, (44543/250000)⟩⟩, ⟨.polynomial 79, [58, 55, 9], ⟨28, true, (317589/1000000)⟩⟩, ⟨.polynomial 38, [58, 56, 5], ⟨38, true, (90847/250000)⟩⟩, ⟨.polynomial 39, [8, 22, 7], ⟨58, true, (24821/50000)⟩⟩, ⟨.polynomial 44, [56, 53, 6], ⟨259, true, (202083/500000)⟩⟩, ⟨.polynomial 47, [55, 54, 6], ⟨279, true, (175509/500000)⟩⟩]
def state98 : List Endpoint := [⟨279, true, (175509/500000)⟩, ⟨259, true, (202083/500000)⟩, ⟨58, true, (24821/50000)⟩, ⟨38, true, (90847/250000)⟩, ⟨28, true, (317589/1000000)⟩, ⟨367, true, (44543/250000)⟩, ⟨179, true, (79433/500000)⟩, ⟨679, true, (82509/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 50, [52, 5, 47], ⟨356, true, (91043/250000)⟩⟩, ⟨.polynomial 51, [50, 49, 7], ⟨149, true, (172433/500000)⟩⟩, ⟨.polynomial 97, [19], ⟨134, false, (682973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [46, 12, 63, 65, 25, 5], ⟨56, true, (202263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [47, 13, 64, 66, 48, 17], ⟨356, false, (268893/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [28, 12, 60, 61, 17, 26], ⟨246, true, (86663/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [29, 13, 61, 62, 47, 55, 4], ⟨146, false, (472643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 54, 12, 59, 29, 3], ⟨57, true, (161941/1000000)⟩⟩]
def state99 : List Endpoint := [⟨57, true, (161941/1000000)⟩, ⟨146, false, (472643/1000000)⟩, ⟨246, true, (86663/500000)⟩, ⟨356, false, (268893/500000)⟩, ⟨56, true, (202263/1000000)⟩, ⟨134, false, (682973/1000000)⟩, ⟨149, true, (172433/500000)⟩, ⟨356, true, (91043/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-90847/250000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-367093/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-306907/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-210023/500000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-146879/200000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-202083/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((682973/1000000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-172433/500000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-175509/500000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-91043/250000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (106275481/100000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-472643/1000000),[11]), ((59011181/100000000),[5, 10]), ((-59011181/100000000),[5]), ((472643/1000000),[3, 10]), ((106275481/100000000),[7]), ((-106275481/100000000),[3, 6]), ((106275481/100000000),[6, 11]), ((-106275481/100000000),[7, 10])]
def factor31 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-317589/1000000),[])]
def factor32 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor33 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-120907/1000000),[])]
def factor34 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-86663/500000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-161941/1000000),[])]
def factor36 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), (-2,[6, 9]), (1,[0, 6]), (2,[7, 8]), (-1,[0, 8]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8]), ((-10137/20000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (90847/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((90847/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (367093/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((367093/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (306907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((306907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (210023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((210023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (146879/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((146879/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (202083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((202083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (682973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((682973/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (172433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((172433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (175509/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((175509/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (91043/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((91043/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (4211/10000) (3049/10000) (106275481/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (4211/10000) (44347/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (44347/250000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (472643/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((472643/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨28, true, (317589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((317589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (120907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((120907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (86663/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((86663/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (161941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((161941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((138113/500000),(33411/100000)), ((271657/1000000),(38123/125000)), ((696397/1000000),(174923/250000)), ((163221/250000),(131249/200000)), ((163221/250000),(167451/250000)), ((163221/250000),(131249/200000)), ((143507/500000),(311271/1000000)), ((236339/1000000),(34019/125000)), ((121113/200000),(634959/1000000)), ((365069/500000),(758229/1000000)), ((970997/1000000),1), ((346563/1000000),(87481/250000)), ((61181/250000),(158211/500000)), ((48403/50000),1)]

def box0 : Box := [((86599/500000),(505783/1000000)), ((133541/1000000),(211749/500000)), ((309439/500000),(105443/125000)), ((433543/1000000),(801959/1000000)), ((126067/250000),(105443/125000)), ((559117/1000000),(869613/1000000)), ((111643/500000),(499713/1000000)), ((86599/500000),(11297/25000)), ((455189/1000000),(757439/1000000)), ((22163/40000),(6793/8000)), ((403683/500000),1), ((129301/500000),(31657/55000)), ((133541/1000000),(438157/1000000)), ((847581/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(133541/1000000)⟩, ⟨1,11,true,(129301/500000)⟩, ⟨2,2,true,(309439/500000)⟩, ⟨3,0,false,(505783/1000000)⟩, ⟨4,12,true,(133541/1000000)⟩, ⟨5,1,false,(211749/500000)⟩, ⟨6,12,false,(438157/1000000)⟩, ⟨6,13,true,(847581/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((86599/500000),(505783/1000000)), ((133541/1000000),(211749/500000)), ((309439/500000),(414421/500000)), ((251309/500000),(759247/1000000)), ((537707/1000000),(105443/125000)), ((559117/1000000),(30963/40000)), ((111643/500000),(499713/1000000)), ((86599/500000),(11297/25000)), ((455189/1000000),(757439/1000000)), ((22163/40000),(6793/8000)), ((857741/1000000),1), ((129301/500000),(557943/1000000)), ((133541/1000000),(438157/1000000)), ((879227/1000000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(537707/1000000)⟩, ⟨8,2,false,(414421/500000)⟩, ⟨8,3,true,(251309/500000)⟩, ⟨8,10,true,(857741/1000000)⟩, ⟨8,11,false,(557943/1000000)⟩, ⟨9,3,false,(759247/1000000)⟩, ⟨10,5,false,(30963/40000)⟩, ⟨10,13,true,(879227/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((86599/500000),(505783/1000000)), ((133541/1000000),(211749/500000)), ((309439/500000),(414421/500000)), ((251309/500000),(759247/1000000)), ((537707/1000000),(105443/125000)), ((559117/1000000),(30963/40000)), ((226541/1000000),(235561/500000)), ((9049/50000),(438849/1000000)), ((484559/1000000),(374163/500000)), ((304661/500000),(103397/125000)), ((857741/1000000),1), ((129301/500000),(557943/1000000)), ((133541/1000000),(438157/1000000)), ((879227/1000000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(304661/500000)⟩, ⟨12,7,true,(9049/50000)⟩, ⟨13,7,false,(438849/1000000)⟩, ⟨14,6,true,(226541/1000000)⟩, ⟨15,8,false,(374163/500000)⟩, ⟨16,9,false,(103397/125000)⟩, ⟨17,8,true,(484559/1000000)⟩, ⟨18,6,false,(235561/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((9049/50000),(505783/1000000)), ((154773/1000000),(211749/500000)), ((309439/500000),(5089/6250)), ((251309/500000),(759247/1000000)), ((537707/1000000),(5089/6250)), ((117167/200000),(30963/40000)), ((226541/1000000),(235561/500000)), ((9049/50000),(438849/1000000)), ((484559/1000000),(374163/500000)), ((304661/500000),(103397/125000)), ((857741/1000000),1), ((129301/500000),(515231/1000000)), ((154773/1000000),(438157/1000000)), ((879227/1000000),1)]
def cutGroup3 : List Cut := [⟨19,4,false,(414421/500000)⟩, ⟨20,2,false,(5089/6250)⟩, ⟨20,11,false,(515231/1000000)⟩, ⟨21,4,false,(5089/6250)⟩, ⟨22,12,true,(154773/1000000)⟩, ⟨23,1,true,(154773/1000000)⟩, ⟨24,0,true,(9049/50000)⟩, ⟨25,5,true,(117167/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((9049/50000),(397151/1000000)), ((39201/250000),(197097/500000)), ((326129/500000),(5089/6250)), ((251309/500000),(759247/1000000)), ((56097/100000),(5089/6250)), ((117167/200000),(30963/40000)), ((226541/1000000),(235561/500000)), ((9049/50000),(438849/1000000)), ((484559/1000000),(374163/500000)), ((304661/500000),(103397/125000)), ((857741/1000000),1), ((275697/1000000),(515231/1000000)), ((39201/250000),(373273/1000000)), ((879227/1000000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(39201/250000)⟩, ⟨1,11,true,(275697/1000000)⟩, ⟨2,2,true,(326129/500000)⟩, ⟨3,0,false,(397151/1000000)⟩, ⟨4,12,true,(39201/250000)⟩, ⟨5,1,false,(197097/500000)⟩, ⟨6,12,false,(373273/1000000)⟩, ⟨7,4,true,(56097/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((9049/50000),(397151/1000000)), ((39201/250000),(197097/500000)), ((326129/500000),(807673/1000000)), ((16973/31250),(734761/1000000)), ((56097/100000),(5089/6250)), ((117167/200000),(9023/12500)), ((226541/1000000),(235561/500000)), ((9049/50000),(404229/1000000)), ((484559/1000000),(374163/500000)), ((304661/500000),(103397/125000)), ((901019/1000000),1), ((275697/1000000),(15369/31250)), ((39201/250000),(373273/1000000)), ((457381/500000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(807673/1000000)⟩, ⟨8,3,true,(16973/31250)⟩, ⟨8,10,true,(901019/1000000)⟩, ⟨8,11,false,(15369/31250)⟩, ⟨9,3,false,(734761/1000000)⟩, ⟨10,5,false,(9023/12500)⟩, ⟨10,13,true,(457381/500000)⟩, ⟨26,7,false,(404229/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((9049/50000),(397151/1000000)), ((39201/250000),(197097/500000)), ((326129/500000),(807673/1000000)), ((16973/31250),(734761/1000000)), ((56097/100000),(5089/6250)), ((117167/200000),(9023/12500)), ((62451/250000),(235561/500000)), ((95279/500000),(174373/500000)), ((253911/500000),(360053/500000)), ((323441/500000),(798923/1000000)), ((901019/1000000),1), ((275697/1000000),(15369/31250)), ((39201/250000),(373273/1000000)), ((457381/500000),1)]
def cutGroup6 : List Cut := [⟨27,8,true,(497767/1000000)⟩, ⟨11,9,true,(323441/500000)⟩, ⟨12,7,true,(95279/500000)⟩, ⟨13,7,false,(174373/500000)⟩, ⟨14,6,true,(62451/250000)⟩, ⟨15,8,false,(360053/500000)⟩, ⟨16,9,false,(798923/1000000)⟩, ⟨17,8,true,(253911/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((9049/50000),(397151/1000000)), ((39201/250000),(197097/500000)), ((326129/500000),(791547/1000000)), ((16973/31250),(9023/12500)), ((56097/100000),(791547/1000000)), ((117167/200000),(9023/12500)), ((62451/250000),(13931/31250)), ((95279/500000),(174373/500000)), ((511251/1000000),(360053/500000)), ((323441/500000),(798923/1000000)), ((901019/1000000),1), ((275697/1000000),(454401/1000000)), ((42987/250000),(373273/1000000)), ((457381/500000),1)]
def cutGroup7 : List Cut := [⟨18,6,false,(13931/31250)⟩, ⟨28,8,true,(511251/1000000)⟩, ⟨29,3,false,(9023/12500)⟩, ⟨19,4,false,(807673/1000000)⟩, ⟨20,2,false,(791547/1000000)⟩, ⟨20,11,false,(454401/1000000)⟩, ⟨21,4,false,(791547/1000000)⟩, ⟨22,12,true,(42987/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((114283/500000),(397151/1000000)), ((23567/125000),(197097/500000)), ((667413/1000000),(791547/1000000)), ((16973/31250),(9023/12500)), ((56097/100000),(791547/1000000)), ((304319/500000),(9023/12500)), ((62451/250000),(222367/500000)), ((95279/500000),(174373/500000)), ((511251/1000000),(360053/500000)), ((323441/500000),(798923/1000000)), ((901019/1000000),1), ((346563/1000000),(454401/1000000)), ((42987/250000),(373273/1000000)), ((457381/500000),1)]
def cutGroup8 : List Cut := [⟨23,1,true,(42987/250000)⟩, ⟨24,0,true,(95279/500000)⟩, ⟨25,2,true,(667413/1000000)⟩, ⟨25,5,true,(304319/500000)⟩, ⟨30,6,false,(222367/500000)⟩, ⟨31,0,true,(114283/500000)⟩, ⟨0,1,true,(23567/125000)⟩, ⟨1,11,true,(346563/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((114283/500000),(33411/100000)), ((23567/125000),(371501/1000000)), ((696397/1000000),(94023/125000)), ((16973/31250),(9023/12500)), ((296351/500000),(791547/1000000)), ((77037/125000),(9023/12500)), ((62451/250000),(222367/500000)), ((95279/500000),(174373/500000)), ((511251/1000000),(360053/500000)), ((323441/500000),(798923/1000000)), ((901019/1000000),1), ((346563/1000000),(454401/1000000)), ((23567/125000),(330433/1000000)), ((457381/500000),1)]
def cutGroup9 : List Cut := [⟨2,2,true,(696397/1000000)⟩, ⟨3,0,false,(33411/100000)⟩, ⟨3,5,true,(77037/125000)⟩, ⟨4,12,true,(23567/125000)⟩, ⟨5,1,false,(371501/1000000)⟩, ⟨6,12,false,(330433/1000000)⟩, ⟨7,4,true,(296351/500000)⟩, ⟨8,2,false,(94023/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((114283/500000),(33411/100000)), ((23567/125000),(371501/1000000)), ((696397/1000000),(94023/125000)), ((163221/250000),(356021/500000)), ((296351/500000),(768391/1000000)), ((77037/125000),(131249/200000)), ((56541/200000),(222367/500000)), ((95279/500000),(174373/500000)), ((511251/1000000),(360053/500000)), ((323441/500000),(798923/1000000)), ((970997/1000000),1), ((346563/1000000),(415519/1000000)), ((23567/125000),(330433/1000000)), ((48403/50000),1)]
def cutGroup10 : List Cut := [⟨8,3,true,(163221/250000)⟩, ⟨8,10,true,(970997/1000000)⟩, ⟨8,11,false,(415519/1000000)⟩, ⟨9,3,false,(356021/500000)⟩, ⟨32,4,false,(768391/1000000)⟩, ⟨10,5,false,(131249/200000)⟩, ⟨10,13,true,(48403/50000)⟩, ⟨33,6,true,(56541/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((114283/500000),(33411/100000)), ((196063/1000000),(371501/1000000)), ((696397/1000000),(94023/125000)), ((163221/250000),(356021/500000)), ((296351/500000),(768391/1000000)), ((77037/125000),(131249/200000)), ((56541/200000),(381303/1000000)), ((236339/1000000),(285959/1000000)), ((284821/500000),(360053/500000)), ((365069/500000),(798923/1000000)), ((970997/1000000),1), ((346563/1000000),(415519/1000000)), ((23567/125000),(330433/1000000)), ((48403/50000),1)]
def cutGroup11 : List Cut := [⟨26,6,false,(392053/1000000)⟩, ⟨26,7,false,(285959/1000000)⟩, ⟨34,1,true,(196063/1000000)⟩, ⟨34,6,false,(381303/1000000)⟩, ⟨35,8,true,(52159/100000)⟩, ⟨27,8,true,(284821/500000)⟩, ⟨11,9,true,(365069/500000)⟩, ⟨12,7,true,(236339/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((138113/500000),(33411/100000)), ((196063/1000000),(40701/125000)), ((696397/1000000),(94023/125000)), ((163221/250000),(356021/500000)), ((314773/500000),(768391/1000000)), ((77037/125000),(131249/200000)), ((143507/500000),(381303/1000000)), ((236339/1000000),(34019/125000)), ((284821/500000),(634959/1000000)), ((365069/500000),(758229/1000000)), ((970997/1000000),1), ((346563/1000000),(415519/1000000)), ((23567/125000),(330433/1000000)), ((48403/50000),1)]
def cutGroup12 : List Cut := [⟨13,0,true,(138113/500000)⟩, ⟨13,7,false,(34019/125000)⟩, ⟨14,1,false,(40701/125000)⟩, ⟨14,6,true,(143507/500000)⟩, ⟨15,4,true,(314773/500000)⟩, ⟨15,8,false,(672133/1000000)⟩, ⟨16,8,false,(634959/1000000)⟩, ⟨16,9,false,(758229/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((138113/500000),(33411/100000)), ((271657/1000000),(38123/125000)), ((696397/1000000),(94023/125000)), ((163221/250000),(131249/200000)), ((314773/500000),(167451/250000)), ((163221/250000),(131249/200000)), ((143507/500000),(311271/1000000)), ((236339/1000000),(34019/125000)), ((121113/200000),(634959/1000000)), ((365069/500000),(758229/1000000)), ((970997/1000000),1), ((346563/1000000),(415519/1000000)), ((23567/125000),(158211/500000)), ((48403/50000),1)]
def cutGroup13 : List Cut := [⟨17,12,false,(158211/500000)⟩, ⟨28,1,false,(38123/125000)⟩, ⟨28,4,false,(167451/250000)⟩, ⟨28,8,true,(121113/200000)⟩, ⟨36,1,true,(271657/1000000)⟩, ⟨36,6,false,(311271/1000000)⟩, ⟨29,3,false,(131249/200000)⟩, ⟨29,5,true,(163221/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨20,2,false,(174923/250000)⟩, ⟨20,11,false,(87481/250000)⟩, ⟨22,12,true,(61181/250000)⟩, ⟨37,4,true,(163221/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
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
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  exact coordinate_false p hbox hs hstate99


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpppm
