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

/-! The scalar contradiction of the AB/EF route Rmppmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpppp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨356, false, (657571/1000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨347, false, (63802607883091/125500000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨235, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (13023832449/100000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35399718713/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (343270194517/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((343270194517/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (815208870337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((815208870337/1000000000000))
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
    cap_seed hs (3,5,9) true (750571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (3,4,7) true (63802607883091/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((63802607883091/125500000000000))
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
    cap_seed hs (2,5,1) true (8347503903/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8347503903/10000000000))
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
    cap_seed hs (0,5,1) true (3287877483/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((3287877483/5000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4376577059/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4376577059/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1179631263/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1179631263/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (1,[389, 56]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (1,[346, 25]), (-1,[46, 235]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 4 5 7 9
def clause : Clause := [[(-1,[457, 189]), (-1,[579, 148]), (-1,[479, 158]), (1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 5 9
def clause : Clause := [[(1,[35, 689]), (-1,[359, 68]), (-1,[59, 368]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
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
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [[(1,[236, 569]), (-1,[256, 369]), (-1,[269, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (-1,[479, 35]), (1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(-1,[478, 259]), (1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (1,[45, 379]), (-1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(-1,[258, 479]), (1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(1,[247, 489]), (-1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C111

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C88.terms (by
      have h := p.upper_area.2
      norm_num [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    signed_clause hs C111.terms (by
      have h := p.upper_area.1
      norm_num [C111.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 82, 51], ⟨56, false, (502203/1000000)⟩⟩, ⟨.polynomial 1, [63, 60, 37], ⟨125, true, (158119/500000)⟩⟩, ⟨.polynomial 2, [86, 77, 85, 79, 21], ⟨15, true, (27139/250000)⟩⟩, ⟨.polynomial 3, [87, 76, 85, 81, 23], ⟨56, true, (19863/125000)⟩⟩, ⟨.polynomial 4, [88, 57, 85, 59, 27], ⟨358, true, (119973/1000000)⟩⟩, ⟨.polynomial 5, [59, 48, 58, 51, 14], ⟨148, true, (118601/1000000)⟩⟩, ⟨.polynomial 6, [61, 46, 60, 48, 9], ⟨349, true, (59539/250000)⟩⟩, ⟨.polynomial 7, [91, 49, 84, 62, 25], ⟨359, true, (74393/250000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (74393/250000)⟩, ⟨349, true, (59539/250000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨358, true, (119973/1000000)⟩, ⟨56, true, (19863/125000)⟩, ⟨15, true, (27139/250000)⟩, ⟨125, true, (158119/500000)⟩, ⟨56, false, (502203/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 42, 5, 0, 15], ⟨59, true, (110781/1000000)⟩⟩, ⟨.polynomial 9, [93, 42, 5, 59, 15], ⟨57, true, (193/1600)⟩⟩, ⟨.polynomial 10, [8, 60, 71, 62, 25], ⟨157, true, (93411/1000000)⟩⟩, ⟨.polynomial 11, [94, 57, 8, 65, 18], ⟨14, true, (71709/500000)⟩⟩, ⟨.polynomial 12, [95, 46, 87, 64, 29], ⟨139, true, (20271/200000)⟩⟩, ⟨.polynomial 13, [78, 62, 72, 67, 27], ⟨146, true, (128663/1000000)⟩⟩, ⟨.polynomial 14, [95, 57, 92, 67, 19], ⟨48, true, (24447/250000)⟩⟩, ⟨.polynomial 15, [10, 87, 44, 97, 7, 88, 14], ⟨389, true, (128989/1000000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (128989/1000000)⟩, ⟨48, true, (24447/250000)⟩, ⟨146, true, (128663/1000000)⟩, ⟨139, true, (20271/200000)⟩, ⟨14, true, (71709/500000)⟩, ⟨157, true, (93411/1000000)⟩, ⟨57, true, (193/1600)⟩, ⟨59, true, (110781/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 91, 62, 96, 70, 7, 23], ⟨49, true, (31583/200000)⟩⟩, ⟨.polynomial 17, [102, 79, 96, 87, 99, 83, 42], ⟨346, true, (56689/500000)⟩⟩, ⟨.polynomial 18, [100, 78, 91, 88, 99, 80, 43], ⟨368, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [57, 103, 90, 74, 2, 69, 23], ⟨47, true, (15143/125000)⟩⟩, ⟨.polynomial 20, [90, 61, 70, 85, 81, 74, 23], ⟨237, true, (98337/500000)⟩⟩, ⟨.polynomial 21, [82, 15, 52, 86, 81, 62, 24], ⟨278, true, (143849/1000000)⟩⟩, ⟨.polynomial 22, [73, 63, 55, 76, 72, 8, 25], ⟨367, true, (69947/500000)⟩⟩, ⟨.polynomial 23, [75, 102, 20, 5, 106, 68, 45], ⟨146, true, (1871/12500)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (1871/12500)⟩, ⟨367, true, (69947/500000)⟩, ⟨278, true, (143849/1000000)⟩, ⟨237, true, (98337/500000)⟩, ⟨47, true, (15143/125000)⟩, ⟨368, true, (112813/1000000)⟩, ⟨346, true, (56689/500000)⟩, ⟨49, true, (31583/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 103, 15, 6, 104, 69, 46], ⟨469, true, (67533/500000)⟩⟩, ⟨.polynomial 25, [109, 64, 20, 5, 106, 69, 41], ⟨347, true, (120521/1000000)⟩⟩, ⟨.polynomial 26, [110, 64, 17, 0, 106, 70, 30], ⟨47, true, (34587/250000)⟩⟩, ⟨.polynomial 27, [60, 64, 58, 2, 59, 65, 29], ⟨678, true, (100497/1000000)⟩⟩, ⟨.polynomial 28, [110, 63, 9, 25, 101, 80, 48], ⟨156, true, (27709/200000)⟩⟩, ⟨.polynomial 29, [73, 56, 59, 23, 67, 64, 31], ⟨178, true, (48617/500000)⟩⟩, ⟨.polynomial 30, [82, 104, 27, 7, 113, 63, 52], ⟨167, true, (93611/1000000)⟩⟩, ⟨.polynomial 31, [23, 104, 22, 12, 111, 63, 53], ⟨689, true, (67497/500000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (67497/500000)⟩, ⟨167, true, (93611/1000000)⟩, ⟨178, true, (48617/500000)⟩, ⟨156, true, (27709/200000)⟩, ⟨678, true, (100497/1000000)⟩, ⟨47, true, (34587/250000)⟩, ⟨347, true, (120521/1000000)⟩, ⟨469, true, (67533/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [116, 58, 23, 79, 112, 63, 36], ⟨78, true, (67143/500000)⟩⟩, ⟨.polynomial 33, [88, 61, 85, 71, 87, 63, 36], ⟨379, true, (16567/100000)⟩⟩, ⟨.polynomial 34, [5, 72, 10, 64, 79, 62, 37], ⟨679, true, (46923/500000)⟩⟩, ⟨.polynomial 35, [119, 62, 32, 19, 118, 64, 42], ⟨89, true, (178889/1000000)⟩⟩, ⟨.polynomial 36, [118, 115, 18], ⟨34, true, (149689/500000)⟩⟩, ⟨.polynomial 37, [59, 27, 87], ⟨37, false, (330289/500000)⟩⟩, ⟨.polynomial 38, [120, 112, 15], ⟨37, true, (162947/500000)⟩⟩, ⟨.polynomial 39, [121, 112, 20], ⟨38, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (298813/1000000)⟩, ⟨37, true, (162947/500000)⟩, ⟨37, false, (330289/500000)⟩, ⟨34, true, (149689/500000)⟩, ⟨89, true, (178889/1000000)⟩, ⟨679, true, (46923/500000)⟩, ⟨379, true, (16567/100000)⟩, ⟨78, true, (67143/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (298813/1000000)⟩, ⟨37, true, (162947/500000)⟩, ⟨37, false, (330289/500000)⟩, ⟨34, true, (149689/500000)⟩, ⟨89, true, (178889/1000000)⟩, ⟨679, true, (46923/500000)⟩, ⟨379, true, (16567/100000)⟩, ⟨78, true, (67143/500000)⟩, ⟨689, true, (67497/500000)⟩, ⟨167, true, (93611/1000000)⟩, ⟨178, true, (48617/500000)⟩, ⟨156, true, (27709/200000)⟩, ⟨678, true, (100497/1000000)⟩, ⟨47, true, (34587/250000)⟩, ⟨347, true, (120521/1000000)⟩, ⟨367, true, (69947/500000)⟩, ⟨278, true, (143849/1000000)⟩, ⟨237, true, (98337/500000)⟩, ⟨48, true, (24447/250000)⟩, ⟨139, true, (20271/200000)⟩, ⟨14, true, (71709/500000)⟩, ⟨157, true, (93411/1000000)⟩, ⟨57, true, (193/1600)⟩, ⟨59, true, (110781/1000000)⟩, ⟨349, true, (59539/250000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨358, true, (119973/1000000)⟩, ⟨56, true, (19863/125000)⟩, ⟨15, true, (27139/250000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨347, false, (63802607883091/125500000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨235, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 73, 74, 77, 78, 81, 83, 84, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 113, 115, 116, 119, 120, 122, 123, 124, 126, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 7, 57], ⟨58, true, (347911/1000000)⟩⟩, ⟨.polynomial 41, [18, 77, 68], ⟨235, true, (191337/500000)⟩⟩, ⟨.polynomial 42, [79, 77, 13], ⟨125, true, (64909/200000)⟩⟩, ⟨.polynomial 43, [79, 19, 60], ⟨258, true, (329849/1000000)⟩⟩, ⟨.polynomial 44, [79, 78, 13], ⟨127, true, (279611/1000000)⟩⟩, ⟨.polynomial 45, [79, 77, 10], ⟨279, true, (139923/500000)⟩⟩, ⟨.polynomial 46, [79, 78, 14], ⟨289, true, (160497/500000)⟩⟩, ⟨.polynomial 47, [74, 22, 65], ⟨356, true, (162947/500000)⟩⟩]
def state5 : List Endpoint := [⟨356, true, (162947/500000)⟩, ⟨289, true, (160497/500000)⟩, ⟨279, true, (139923/500000)⟩, ⟨127, true, (279611/1000000)⟩, ⟨258, true, (329849/1000000)⟩, ⟨125, true, (64909/200000)⟩, ⟨235, true, (191337/500000)⟩, ⟨58, true, (347911/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 14, 64], ⟨359, true, (35167/100000)⟩⟩, ⟨.polynomial 49, [30, 66, 19], ⟨158, true, (56729/200000)⟩⟩, ⟨.polynomial 50, [68, 67, 22], ⟨568, true, (286497/1000000)⟩⟩, ⟨.polynomial 51, [101, 13], ⟨17, true, (49421/500000)⟩⟩, ⟨.polynomial 52, [10, 52], ⟨234, true, (24913/200000)⟩⟩, ⟨.polynomial 53, [83, 49], ⟨137, true, (220277/1000000)⟩⟩, ⟨.polynomial 54, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 55, [], ⟨238, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨137, true, (220277/1000000)⟩, ⟨234, true, (24913/200000)⟩, ⟨17, true, (49421/500000)⟩, ⟨568, true, (286497/1000000)⟩, ⟨158, true, (56729/200000)⟩, ⟨359, true, (35167/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 57, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [71, 95, 45, 110, 18, 100, 44], ⟨368, true, (199/1600)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [71, 92, 103, 111, 4, 3], ⟨236, false, (207197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 93, 104, 112, 40, 100, 45], ⟨146, true, (22759/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 94, 105, 113, 9, 16, 31], ⟨167, true, (64061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 14, 49, 111, 107, 41, 81], ⟨169, true, (47259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 90, 45, 24, 41, 92, 86], ⟨478, true, (93509/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (93509/1000000)⟩, ⟨169, true, (47259/500000)⟩, ⟨167, true, (64061/500000)⟩, ⟨146, true, (22759/125000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨368, true, (199/1600)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 91, 46, 25, 109, 43, 83], ⟨179, true, (11769/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [74, 91, 111, 114, 10, 7], ⟨26, false, (42757/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 92, 112, 115, 44, 95, 51], ⟨468, true, (97297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [75, 8, 111, 116, 118, 26], ⟨56, true, (85079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 9, 112, 117, 78, 54], ⟨356, false, (35567/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 10, 113, 118, 42, 43, 5], ⟨467, true, (107713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [78, 11, 114, 119, 58, 98, 20], ⟨156, true, (190897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [79, 12, 115, 120, 54, 22, 86], ⟨569, true, (177593/1000000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (177593/1000000)⟩, ⟨156, true, (190897/1000000)⟩, ⟨467, true, (107713/1000000)⟩, ⟨356, false, (35567/62500)⟩, ⟨56, true, (85079/500000)⟩, ⟨468, true, (97297/1000000)⟩, ⟨26, false, (42757/200000)⟩, ⟨179, true, (11769/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [78, 96, 54, 45, 32, 101, 58], ⟨378, true, (31537/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [76, 100, 109, 50, 75, 71], ⟨127, false, (88671/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [77, 101, 110, 51, 31, 102], ⟨157, true, (94441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [76, 100, 107, 118, 128, 125, 120], ⟨16, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [75, 15, 111, 115, 30, 97, 11], ⟨679, true, (131963/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 15, 111, 112, 24, 107, 51], ⟨346, true, (162859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [73, 3, 24, 105, 107, 101, 63], ⟨478, true, (95723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [10, 97, 54, 106, 24, 92, 13], ⟨27, false, (270053/500000)⟩⟩]
def state9 : List Endpoint := [⟨27, false, (270053/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨346, true, (162859/1000000)⟩, ⟨679, true, (131963/1000000)⟩, ⟨16, true, (58023/500000)⟩, ⟨157, true, (94441/1000000)⟩, ⟨127, false, (88671/125000)⟩, ⟨378, true, (31537/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, false, (270053/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨346, true, (162859/1000000)⟩, ⟨679, true, (131963/1000000)⟩, ⟨16, true, (58023/500000)⟩, ⟨378, true, (31537/250000)⟩, ⟨569, true, (177593/1000000)⟩, ⟨156, true, (190897/1000000)⟩, ⟨467, true, (107713/1000000)⟩, ⟨356, false, (35567/62500)⟩, ⟨56, true, (85079/500000)⟩, ⟨468, true, (97297/1000000)⟩, ⟨169, true, (47259/500000)⟩, ⟨146, true, (22759/125000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨368, true, (199/1600)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨234, true, (24913/200000)⟩, ⟨568, true, (286497/1000000)⟩, ⟨158, true, (56729/200000)⟩, ⟨359, true, (35167/100000)⟩, ⟨356, true, (162947/500000)⟩, ⟨289, true, (160497/500000)⟩, ⟨258, true, (329849/1000000)⟩, ⟨235, true, (191337/500000)⟩, ⟨58, true, (347911/1000000)⟩, ⟨34, true, (149689/500000)⟩, ⟨89, true, (178889/1000000)⟩, ⟨689, true, (67497/500000)⟩, ⟨47, true, (34587/250000)⟩, ⟨347, true, (120521/1000000)⟩, ⟨367, true, (69947/500000)⟩, ⟨48, true, (24447/250000)⟩, ⟨349, true, (59539/250000)⟩, ⟨148, true, (118601/1000000)⟩, ⟨15, true, (27139/250000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20, 21, 23, 25, 27, 29, 30, 31, 32, 33, 36, 38, 39, 43, 44, 48, 53, 54, 55, 58, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 62, 32, 71, 91, 10], ⟨57, true, (17653/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [10, 63, 33, 72, 91, 37, 5], ⟨17, true, (68817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 64, 34, 73, 74, 9], ⟨157, true, (321/3125)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 0, 69, 71, 90, 13, 7], ⟨67, true, (54789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [43, 64, 69, 72, 31, 95, 92], ⟨37, true, (365289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [44, 65, 70, 73, 38, 31, 33], ⟨78, true, (81717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [45, 66, 71, 74, 24, 31, 89], ⟨237, true, (25791/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [46, 67, 72, 75, 88, 31, 30], ⟨278, true, (185129/1000000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (185129/1000000)⟩, ⟨237, true, (25791/125000)⟩, ⟨78, true, (81717/500000)⟩, ⟨37, true, (365289/1000000)⟩, ⟨67, true, (54789/500000)⟩, ⟨157, true, (321/3125)⟩, ⟨17, true, (68817/500000)⟩, ⟨57, true, (17653/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [47, 68, 73, 76, 10, 30, 77], ⟨367, true, (38251/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [48, 69, 74, 77, 22, 16, 21], ⟨167, true, (32743/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [49, 70, 75, 78, 45, 30, 68], ⟨178, true, (67929/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [50, 71, 76, 79, 22, 30, 40], ⟨678, true, (71133/500000)⟩⟩, ⟨.polynomial 58, [33, 66], ⟨59, true, (113443/1000000)⟩⟩, ⟨.polynomial 59, [104, 54], ⟨39, true, (290359/1000000)⟩⟩, ⟨.polynomial 60, [10, 76], ⟨35, true, (177357/250000)⟩⟩, ⟨.polynomial 61, [104, 102, 17], ⟨34, true, (348859/1000000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (348859/1000000)⟩, ⟨35, true, (177357/250000)⟩, ⟨39, true, (290359/1000000)⟩, ⟨59, true, (113443/1000000)⟩, ⟨678, true, (71133/500000)⟩, ⟨178, true, (67929/500000)⟩, ⟨167, true, (32743/250000)⟩, ⟨367, true, (38251/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [105, 20, 86], ⟨13, true, (151023/500000)⟩⟩, ⟨.polynomial 63, [106, 102, 32], ⟨38, true, (2483/8000)⟩⟩, ⟨.polynomial 64, [17, 12, 79], ⟨58, true, (198829/500000)⟩⟩, ⟨.polynomial 65, [12, 98, 90], ⟨235, true, (49041/125000)⟩⟩, ⟨.polynomial 66, [99, 12, 81], ⟨258, true, (371129/1000000)⟩⟩, ⟨.polynomial 67, [101, 97, 27], ⟨259, true, (363593/1000000)⟩⟩, ⟨.polynomial 68, [100, 99, 12], ⟨127, true, (79243/250000)⟩⟩, ⟨.polynomial 69, [100, 99, 26], ⟨279, true, (317963/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (317963/1000000)⟩, ⟨127, true, (79243/250000)⟩, ⟨259, true, (363593/1000000)⟩, ⟨258, true, (371129/1000000)⟩, ⟨235, true, (49041/125000)⟩, ⟨58, true, (198829/500000)⟩, ⟨38, true, (2483/8000)⟩, ⟨13, true, (151023/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (317963/1000000)⟩, ⟨127, true, (79243/250000)⟩, ⟨259, true, (363593/1000000)⟩, ⟨258, true, (371129/1000000)⟩, ⟨235, true, (49041/125000)⟩, ⟨58, true, (198829/500000)⟩, ⟨38, true, (2483/8000)⟩, ⟨13, true, (151023/500000)⟩, ⟨34, true, (348859/1000000)⟩, ⟨35, true, (177357/250000)⟩, ⟨39, true, (290359/1000000)⟩, ⟨59, true, (113443/1000000)⟩, ⟨678, true, (71133/500000)⟩, ⟨178, true, (67929/500000)⟩, ⟨367, true, (38251/250000)⟩, ⟨37, true, (365289/1000000)⟩, ⟨157, true, (321/3125)⟩, ⟨17, true, (68817/500000)⟩, ⟨27, false, (270053/500000)⟩, ⟨478, true, (95723/1000000)⟩, ⟨378, true, (31537/250000)⟩, ⟨467, true, (107713/1000000)⟩, ⟨356, false, (35567/62500)⟩, ⟨169, true, (47259/500000)⟩, ⟨146, true, (22759/125000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨359, true, (35167/100000)⟩, ⟨47, true, (34587/250000)⟩, ⟨347, true, (120521/1000000)⟩, ⟨349, true, (59539/250000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (125797/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 21, 22, 24, 25, 29, 32, 33, 36, 37, 38, 40, 41, 45, 54, 55, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [66, 14, 57], ⟨356, true, (84751/250000)⟩⟩, ⟨.polynomial 71, [64, 62, 17], ⟨145, true, (3609/12500)⟩⟩, ⟨.polynomial 72, [65, 23, 59], ⟨456, true, (293713/1000000)⟩⟩, ⟨.polynomial 73, [19, 59, 16], ⟨158, true, (165789/500000)⟩⟩, ⟨.polynomial 74, [61, 60, 16], ⟨568, true, (164133/500000)⟩⟩, ⟨.polynomial 2, [14, 85, 12, 16, 52], ⟨15, true, (1879/15625)⟩⟩, ⟨.polynomial 3, [15, 85, 88, 11, 54], ⟨56, true, (90401/500000)⟩⟩, ⟨.polynomial 4, [16, 75, 13, 77, 57], ⟨358, true, (126453/1000000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (126453/1000000)⟩, ⟨56, true, (90401/500000)⟩, ⟨15, true, (1879/15625)⟩, ⟨568, true, (164133/500000)⟩, ⟨158, true, (165789/500000)⟩, ⟨456, true, (293713/1000000)⟩, ⟨145, true, (3609/12500)⟩, ⟨356, true, (84751/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [14, 36, 18, 0, 57], ⟨389, true, (20857/125000)⟩⟩, ⟨.polynomial 5, [78, 71, 77, 7, 48], ⟨148, true, (120209/1000000)⟩⟩, ⟨.polynomial 8, [19, 68, 4, 38, 48], ⟨59, true, (61923/500000)⟩⟩, ⟨.polynomial 9, [20, 68, 4, 77, 33], ⟨57, true, (36371/250000)⟩⟩, ⟨.polynomial 12, [19, 70, 92, 79, 57], ⟨139, true, (20923/200000)⟩⟩, ⟨.polynomial 76, [88, 78, 86, 12, 38], ⟨156, true, (12119/62500)⟩⟩, ⟨.polynomial 77, [89, 78, 85, 13, 39], ⟨569, true, (12119/62500)⟩⟩, ⟨.polynomial 14, [21, 77, 20, 83, 52], ⟨48, true, (62041/500000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (62041/500000)⟩, ⟨569, true, (12119/62500)⟩, ⟨156, true, (12119/62500)⟩, ⟨139, true, (20923/200000)⟩, ⟨57, true, (36371/250000)⟩, ⟨59, true, (61923/500000)⟩, ⟨148, true, (120209/1000000)⟩, ⟨389, true, (20857/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [91, 22, 11, 101, 19, 98, 65], ⟨268, true, (107421/1000000)⟩⟩, ⟨.polynomial 79, [47, 6, 77, 26, 48, 5, 63], ⟨379, true, (20933/125000)⟩⟩, ⟨.polynomial 18, [100, 21, 97, 22, 24, 93, 70], ⟨368, true, (144733/1000000)⟩⟩, ⟨.polynomial 80, [84, 21, 42, 23, 6, 94, 59], ⟨369, true, (48293/500000)⟩⟩, ⟨.polynomial 81, [39, 22, 79, 94, 80, 23, 61], ⟨789, true, (112997/1000000)⟩⟩, ⟨.polynomial 20, [25, 82, 87, 98, 95, 90, 56], ⟨237, true, (3366/15625)⟩⟩, ⟨.polynomial 22, [21, 83, 79, 91, 88, 46, 57], ⟨367, true, (79329/500000)⟩⟩, ⟨.polynomial 25, [32, 42, 15, 52, 29, 86, 67], ⟨347, true, (13113/100000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (13113/100000)⟩, ⟨367, true, (79329/500000)⟩, ⟨237, true, (3366/15625)⟩, ⟨789, true, (112997/1000000)⟩, ⟨369, true, (48293/500000)⟩, ⟨368, true, (144733/1000000)⟩, ⟨379, true, (20933/125000)⟩, ⟨268, true, (107421/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [33, 84, 13, 0, 34, 87, 60], ⟨47, true, (36379/250000)⟩⟩, ⟨.polynomial 31, [53, 104, 14, 6, 35, 20, 74], ⟨689, true, (83473/500000)⟩⟩, ⟨.polynomial 32, [35, 5, 15, 46, 36, 82, 62], ⟨78, true, (81797/500000)⟩⟩, ⟨.polynomial 35, [36, 80, 21, 18, 34, 81, 65], ⟨89, true, (9741/50000)⟩⟩, ⟨.polynomial 82, [111, 21, 103], ⟨25, true, (183401/500000)⟩⟩, ⟨.polynomial 39, [111, 108, 10], ⟨38, true, (330733/1000000)⟩⟩, ⟨.polynomial 40, [18, 3, 86], ⟨58, true, (201039/500000)⟩⟩, ⟨.polynomial 83, [56, 106, 53], ⟨235, false, (683269/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, false, (683269/1000000)⟩, ⟨58, true, (201039/500000)⟩, ⟨38, true, (330733/1000000)⟩, ⟨25, true, (183401/500000)⟩, ⟨89, true, (9741/50000)⟩, ⟨78, true, (81797/500000)⟩, ⟨689, true, (83473/500000)⟩, ⟨47, true, (36379/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [10, 106, 98], ⟨235, true, (25089/62500)⟩⟩, ⟨.polynomial 42, [108, 106, 19], ⟨125, true, (5936/15625)⟩⟩, ⟨.polynomial 84, [109, 105, 19], ⟨259, true, (5936/15625)⟩⟩, ⟨.polynomial 46, [18, 106, 9], ⟨289, true, (367367/1000000)⟩⟩, ⟨.polynomial 47, [102, 13, 93], ⟨356, true, (172329/500000)⟩⟩, ⟨.polynomial 48, [103, 19, 92], ⟨359, true, (44183/125000)⟩⟩, ⟨.polynomial 85, [94, 93, 17], ⟨589, true, (298997/1000000)⟩⟩, ⟨.polynomial 86, [39, 57], ⟨79, true, (15009/100000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (15009/100000)⟩, ⟨589, true, (298997/1000000)⟩, ⟨359, true, (44183/125000)⟩, ⟨356, true, (172329/500000)⟩, ⟨289, true, (367367/1000000)⟩, ⟨259, true, (5936/15625)⟩, ⟨125, true, (5936/15625)⟩, ⟨235, true, (25089/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [7, 81], ⟨234, true, (32667/250000)⟩⟩, ⟨.polynomial 87, [38, 63], ⟨345, true, (130327/1000000)⟩⟩, ⟨.polynomial 88, [0], ⟨135, false, (869673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [94, 26, 122, 126, 32, 8, 4], ⟨569, true, (196239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 27, 123, 127, 61, 45, 57], ⟨167, true, (10413/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 28, 124, 128, 5, 45, 24], ⟨679, true, (773/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [95, 9, 39, 128, 30, 114, 108], ⟨468, true, (52627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 10, 40, 129, 127, 34, 105], ⟨169, true, (47701/500000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (47701/500000)⟩, ⟨468, true, (52627/500000)⟩, ⟨679, true, (773/5000)⟩, ⟨167, true, (10413/62500)⟩, ⟨569, true, (196239/1000000)⟩, ⟨135, false, (869673/1000000)⟩, ⟨345, true, (130327/1000000)⟩, ⟨234, true, (32667/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨169, true, (47701/500000)⟩, ⟨468, true, (52627/500000)⟩, ⟨679, true, (773/5000)⟩, ⟨167, true, (10413/62500)⟩, ⟨569, true, (196239/1000000)⟩, ⟨135, false, (869673/1000000)⟩, ⟨345, true, (130327/1000000)⟩, ⟨234, true, (32667/250000)⟩, ⟨79, true, (15009/100000)⟩, ⟨359, true, (44183/125000)⟩, ⟨356, true, (172329/500000)⟩, ⟨289, true, (367367/1000000)⟩, ⟨259, true, (5936/15625)⟩, ⟨125, true, (5936/15625)⟩, ⟨235, true, (25089/62500)⟩, ⟨235, false, (683269/1000000)⟩, ⟨58, true, (201039/500000)⟩, ⟨38, true, (330733/1000000)⟩, ⟨25, true, (183401/500000)⟩, ⟨89, true, (9741/50000)⟩, ⟨689, true, (83473/500000)⟩, ⟨47, true, (36379/250000)⟩, ⟨347, true, (13113/100000)⟩, ⟨367, true, (79329/500000)⟩, ⟨237, true, (3366/15625)⟩, ⟨789, true, (112997/1000000)⟩, ⟨369, true, (48293/500000)⟩, ⟨368, true, (144733/1000000)⟩, ⟨379, true, (20933/125000)⟩, ⟨48, true, (62041/500000)⟩, ⟨139, true, (20923/200000)⟩, ⟨57, true, (36371/250000)⟩, ⟨59, true, (61923/500000)⟩, ⟨148, true, (120209/1000000)⟩, ⟨358, true, (126453/1000000)⟩, ⟨15, true, (1879/15625)⟩, ⟨568, true, (164133/500000)⟩, ⟨158, true, (165789/500000)⟩, ⟨258, true, (371129/1000000)⟩, ⟨13, true, (151023/500000)⟩, ⟨34, true, (348859/1000000)⟩, ⟨35, true, (177357/250000)⟩, ⟨39, true, (290359/1000000)⟩, ⟨37, true, (365289/1000000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 40, 42, 43, 44, 51, 55, 56, 57, 58, 63, 73, 74, 75, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 77, 31, 43, 29, 79, 74], ⟨478, true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [63, 28, 90, 93, 42, 17], ⟨56, true, (45381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [64, 29, 91, 94, 65, 36], ⟨356, false, (284007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [65, 30, 92, 95, 38, 81, 40], ⟨156, true, (206603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 81, 88, 28, 50, 70], ⟨27, false, (26803/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 82, 89, 29, 23, 46], ⟨57, true, (73243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [21, 83, 90, 30, 63, 60], ⟨127, false, (697017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [22, 84, 91, 31, 20, 85], ⟨157, true, (55639/500000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (55639/500000)⟩, ⟨127, false, (697017/1000000)⟩, ⟨57, true, (73243/500000)⟩, ⟨27, false, (26803/50000)⟩, ⟨156, true, (206603/1000000)⟩, ⟨356, false, (284007/500000)⟩, ⟨56, true, (45381/250000)⟩, ⟨478, true, (48153/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [23, 85, 92, 32, 20, 17], ⟨579, true, (49909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 35, 90, 97, 103, 48, 99], ⟨16, true, (118901/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 13, 92, 93, 17, 90, 32], ⟨346, true, (4293/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 80, 34, 88, 50, 46, 1], ⟨17, true, (29853/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 4, 85, 87, 103, 10, 2], ⟨67, true, (111931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [62, 4, 85, 88, 53, 54, 55], ⟨37, true, (19293/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [63, 5, 86, 89, 43, 30, 33], ⟨78, true, (193199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [64, 6, 87, 90, 101, 53, 26], ⟨278, true, (202501/1000000)⟩⟩]
def state20 : List Endpoint := [⟨278, true, (202501/1000000)⟩, ⟨78, true, (193199/1000000)⟩, ⟨37, true, (19293/50000)⟩, ⟨67, true, (111931/1000000)⟩, ⟨17, true, (29853/200000)⟩, ⟨346, true, (4293/25000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨579, true, (49909/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [65, 7, 88, 91, 96, 94, 46], ⟨137, true, (241517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [66, 8, 89, 92, 6, 27, 43], ⟨367, true, (32347/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [67, 9, 90, 93, 51, 55, 85], ⟨178, true, (18259/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [68, 10, 91, 94, 20, 55, 39], ⟨678, true, (2021/12500)⟩⟩, ⟨.polynomial 59, [61, 71], ⟨39, true, (148407/500000)⟩⟩, ⟨.polynomial 60, [8, 90], ⟨35, true, (711781/1000000)⟩⟩, ⟨.polynomial 61, [114, 113, 11], ⟨34, true, (8943/25000)⟩⟩, ⟨.polynomial 62, [115, 13, 99], ⟨13, true, (304901/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (304901/1000000)⟩, ⟨34, true, (8943/25000)⟩, ⟨35, true, (711781/1000000)⟩, ⟨39, true, (148407/500000)⟩, ⟨678, true, (2021/12500)⟩, ⟨178, true, (18259/125000)⟩, ⟨367, true, (32347/200000)⟩, ⟨137, true, (241517/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (304901/1000000)⟩, ⟨34, true, (8943/25000)⟩, ⟨35, true, (711781/1000000)⟩, ⟨39, true, (148407/500000)⟩, ⟨678, true, (2021/12500)⟩, ⟨178, true, (18259/125000)⟩, ⟨367, true, (32347/200000)⟩, ⟨137, true, (241517/1000000)⟩, ⟨278, true, (202501/1000000)⟩, ⟨78, true, (193199/1000000)⟩, ⟨37, true, (19293/50000)⟩, ⟨17, true, (29853/200000)⟩, ⟨579, true, (49909/500000)⟩, ⟨157, true, (55639/500000)⟩, ⟨57, true, (73243/500000)⟩, ⟨27, false, (26803/50000)⟩, ⟨156, true, (206603/1000000)⟩, ⟨356, false, (284007/500000)⟩, ⟨478, true, (48153/500000)⟩, ⟨169, true, (47701/500000)⟩, ⟨679, true, (773/5000)⟩, ⟨167, true, (10413/62500)⟩, ⟨569, true, (196239/1000000)⟩, ⟨135, false, (869673/1000000)⟩, ⟨345, true, (130327/1000000)⟩, ⟨79, true, (15009/100000)⟩, ⟨235, true, (25089/62500)⟩, ⟨235, false, (683269/1000000)⟩, ⟨38, true, (330733/1000000)⟩, ⟨47, true, (36379/250000)⟩, ⟨789, true, (112997/1000000)⟩, ⟨369, true, (48293/500000)⟩, ⟨379, true, (20933/125000)⟩, ⟨59, true, (61923/500000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 32, 38, 39, 41, 45, 49, 50, 52, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 89, [29, 14, 65], ⟨45, true, (192501/500000)⟩⟩, ⟨.polynomial 64, [15, 10, 59], ⟨58, true, (86537/200000)⟩⟩, ⟨.polynomial 1, [76, 74, 18], ⟨125, true, (392603/1000000)⟩⟩, ⟨.polynomial 66, [76, 11, 61], ⟨258, true, (388501/1000000)⟩⟩, ⟨.polynomial 67, [78, 74, 26], ⟨259, true, (382239/1000000)⟩⟩, ⟨.polynomial 68, [77, 76, 26], ⟨127, true, (11019/31250)⟩⟩, ⟨.polynomial 69, [77, 76, 26], ⟨279, true, (1703/5000)⟩⟩, ⟨.polynomial 90, [74, 14, 20], ⟨135, true, (89159/200000)⟩⟩]
def state22 : List Endpoint := [⟨135, true, (89159/200000)⟩, ⟨279, true, (1703/5000)⟩, ⟨127, true, (11019/31250)⟩, ⟨259, true, (382239/1000000)⟩, ⟨258, true, (388501/1000000)⟩, ⟨125, true, (392603/1000000)⟩, ⟨58, true, (86537/200000)⟩, ⟨45, true, (192501/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [75, 14, 67], ⟨356, true, (69547/200000)⟩⟩, ⟨.polynomial 91, [76, 41, 21], ⟨359, true, (180141/500000)⟩⟩, ⟨.polynomial 71, [75, 73, 23], ⟨145, true, (148639/500000)⟩⟩, ⟨.polynomial 74, [70, 69, 15], ⟨568, true, (2173/6250)⟩⟩, ⟨.polynomial 92, [70, 24, 42], ⟨589, true, (61163/200000)⟩⟩, ⟨.polynomial 2, [15, 92, 13, 46, 64], ⟨15, true, (15589/125000)⟩⟩, ⟨.polynomial 3, [16, 92, 95, 12, 66], ⟨56, true, (93453/500000)⟩⟩, ⟨.polynomial 4, [17, 83, 43, 39, 69], ⟨358, true, (32901/250000)⟩⟩]
def state23 : List Endpoint := [⟨358, true, (32901/250000)⟩, ⟨56, true, (93453/500000)⟩, ⟨15, true, (15589/125000)⟩, ⟨589, true, (61163/200000)⟩, ⟨568, true, (2173/6250)⟩, ⟨145, true, (148639/500000)⟩, ⟨359, true, (180141/500000)⟩, ⟨356, true, (69547/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [44, 6, 19, 0, 69], ⟨389, true, (90493/500000)⟩⟩, ⟨.polynomial 5, [86, 81, 85, 6, 60], ⟨148, true, (973/8000)⟩⟩, ⟨.polynomial 93, [20, 82, 17, 2, 66], ⟨345, true, (33527/250000)⟩⟩, ⟨.polynomial 8, [21, 79, 5, 9, 42], ⟨59, true, (6389/50000)⟩⟩, ⟨.polynomial 9, [22, 79, 5, 87, 37], ⟨57, true, (7357/50000)⟩⟩, ⟨.polynomial 10, [18, 88, 94, 13, 48], ⟨157, true, (57057/500000)⟩⟩, ⟨.polynomial 94, [95, 12, 17, 89, 49], ⟨579, true, (12633/125000)⟩⟩, ⟨.polynomial 12, [23, 83, 102, 15, 72], ⟨139, true, (106169/1000000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (106169/1000000)⟩, ⟨579, true, (12633/125000)⟩, ⟨157, true, (57057/500000)⟩, ⟨57, true, (7357/50000)⟩, ⟨59, true, (6389/50000)⟩, ⟨345, true, (33527/250000)⟩, ⟨148, true, (973/8000)⟩, ⟨389, true, (90493/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [98, 55, 94, 15, 58], ⟨569, true, (24929/125000)⟩⟩, ⟨.polynomial 14, [53, 89, 23, 93, 67], ⟨48, true, (33447/250000)⟩⟩, ⟨.polynomial 78, [100, 54, 14, 110, 22, 107, 79], ⟨268, true, (113501/1000000)⟩⟩, ⟨.polynomial 18, [108, 23, 105, 53, 55, 101, 83], ⟨368, true, (30209/200000)⟩⟩, ⟨.polynomial 80, [94, 23, 47, 54, 4, 102, 72], ⟨369, true, (100291/1000000)⟩⟩, ⟨.polynomial 81, [47, 24, 90, 102, 91, 25, 74], ⟨789, true, (14781/125000)⟩⟩, ⟨.polynomial 20, [56, 93, 97, 106, 103, 99, 70], ⟨237, true, (216929/1000000)⟩⟩, ⟨.polynomial 25, [33, 49, 15, 60, 59, 96, 79], ⟨347, true, (67969/500000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (67969/500000)⟩, ⟨237, true, (216929/1000000)⟩, ⟨789, true, (14781/125000)⟩, ⟨369, true, (100291/1000000)⟩, ⟨368, true, (30209/200000)⟩, ⟨268, true, (113501/1000000)⟩, ⟨48, true, (33447/250000)⟩, ⟨569, true, (24929/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [34, 94, 12, 0, 35, 97, 73], ⟨47, true, (148113/1000000)⟩⟩, ⟨.polynomial 31, [23, 111, 13, 5, 36, 21, 86], ⟨689, true, (178451/1000000)⟩⟩, ⟨.polynomial 95, [35, 11, 15, 59, 36, 96, 84], ⟨379, true, (88751/500000)⟩⟩, ⟨.polynomial 35, [37, 92, 21, 18, 35, 22, 58], ⟨89, true, (41857/200000)⟩⟩, ⟨.polynomial 82, [118, 21, 110], ⟨25, true, (186453/500000)⟩⟩, ⟨.polynomial 39, [118, 115, 9], ⟨38, true, (67409/200000)⟩⟩, ⟨.polynomial 40, [17, 47, 96], ⟨58, true, (433339/1000000)⟩⟩, ⟨.polynomial 83, [73, 113, 56], ⟨235, false, (682211/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, false, (682211/1000000)⟩, ⟨58, true, (433339/1000000)⟩, ⟨38, true, (67409/200000)⟩, ⟨25, true, (186453/500000)⟩, ⟨89, true, (41857/200000)⟩, ⟨379, true, (88751/500000)⟩, ⟨689, true, (178451/1000000)⟩, ⟨47, true, (148113/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨235, false, (682211/1000000)⟩, ⟨58, true, (433339/1000000)⟩, ⟨38, true, (67409/200000)⟩, ⟨25, true, (186453/500000)⟩, ⟨89, true, (41857/200000)⟩, ⟨379, true, (88751/500000)⟩, ⟨689, true, (178451/1000000)⟩, ⟨47, true, (148113/1000000)⟩, ⟨347, true, (67969/500000)⟩, ⟨237, true, (216929/1000000)⟩, ⟨789, true, (14781/125000)⟩, ⟨369, true, (100291/1000000)⟩, ⟨368, true, (30209/200000)⟩, ⟨268, true, (113501/1000000)⟩, ⟨48, true, (33447/250000)⟩, ⟨569, true, (24929/125000)⟩, ⟨139, true, (106169/1000000)⟩, ⟨579, true, (12633/125000)⟩, ⟨157, true, (57057/500000)⟩, ⟨57, true, (7357/50000)⟩, ⟨59, true, (6389/50000)⟩, ⟨345, true, (33527/250000)⟩, ⟨148, true, (973/8000)⟩, ⟨358, true, (32901/250000)⟩, ⟨56, true, (93453/500000)⟩, ⟨15, true, (15589/125000)⟩, ⟨568, true, (2173/6250)⟩, ⟨356, true, (69547/200000)⟩, ⟨279, true, (1703/5000)⟩, ⟨127, true, (11019/31250)⟩, ⟨258, true, (388501/1000000)⟩, ⟨125, true, (392603/1000000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨34, true, (8943/25000)⟩, ⟨35, true, (711781/1000000)⟩, ⟨39, true, (148407/500000)⟩, ⟨178, true, (18259/125000)⟩, ⟨367, true, (32347/200000)⟩, ⟨137, true, (241517/1000000)⟩, ⟨37, true, (19293/50000)⟩, ⟨17, true, (29853/200000)⟩, ⟨27, false, (26803/50000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 31, 33, 34, 36, 37, 40, 41, 42, 43, 45, 46, 47, 50, 51, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [9, 80, 74], ⟨235, true, (402929/1000000)⟩⟩, ⟨.polynomial 84, [82, 78, 16], ⟨259, true, (48179/125000)⟩⟩, ⟨.polynomial 46, [15, 79, 8], ⟨289, true, (48119/125000)⟩⟩, ⟨.polynomial 96, [77, 41, 21], ⟨135, true, (448631/1000000)⟩⟩, ⟨.polynomial 48, [78, 9, 21], ⟨359, true, (185783/500000)⟩⟩, ⟨.polynomial 49, [23, 70, 41], ⟨158, true, (176593/500000)⟩⟩, ⟨.polynomial 85, [71, 23, 16], ⟨589, true, (39039/125000)⟩⟩, ⟨.polynomial 86, [35, 48], ⟨79, true, (81061/500000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (81061/500000)⟩, ⟨589, true, (39039/125000)⟩, ⟨158, true, (176593/500000)⟩, ⟨359, true, (185783/500000)⟩, ⟨135, true, (448631/1000000)⟩, ⟨289, true, (48119/125000)⟩, ⟨259, true, (48179/125000)⟩, ⟨235, true, (402929/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [7, 60], ⟨234, true, (65579/500000)⟩⟩, ⟨.polynomial 88, [30], ⟨135, false, (216473/250000)⟩⟩, ⟨.polynomial 88, [6], ⟨345, false, (551369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [73, 24, 96, 100, 31, 9, 4], ⟨569, true, (40403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 25, 97, 101, 52, 41, 48], ⟨167, true, (907/5000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [75, 26, 98, 102, 5, 41, 23], ⟨679, true, (82283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 41, 38, 102, 28, 89, 85], ⟨468, true, (13653/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 42, 39, 103, 101, 31, 82], ⟨169, true, (19163/200000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (19163/200000)⟩, ⟨468, true, (13653/125000)⟩, ⟨679, true, (82283/500000)⟩, ⟨167, true, (907/5000)⟩, ⟨569, true, (40403/200000)⟩, ⟨345, false, (551369/1000000)⟩, ⟨135, false, (216473/250000)⟩, ⟨234, true, (65579/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 90, 35, 55, 30, 91, 87], ⟨478, true, (97339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 29, 102, 105, 51, 18], ⟨56, true, (187013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 30, 103, 106, 78, 41], ⟨356, false, (141793/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 31, 104, 107, 26, 27, 2], ⟨467, true, (11711/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 32, 105, 108, 45, 16, 14], ⟨156, true, (8597/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [21, 95, 101, 30, 65, 84], ⟨27, false, (535821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 96, 102, 31, 25, 56], ⟨57, true, (73933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [23, 97, 103, 32, 77, 74], ⟨127, false, (174201/250000)⟩⟩]
def state29 : List Endpoint := [⟨127, false, (174201/250000)⟩, ⟨57, true, (73933/500000)⟩, ⟨27, false, (535821/1000000)⟩, ⟨156, true, (8597/40000)⟩, ⟨467, true, (11711/100000)⟩, ⟨356, false, (141793/250000)⟩, ⟨56, true, (187013/1000000)⟩, ⟨478, true, (97339/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [24, 98, 104, 33, 55, 20], ⟨157, true, (57339/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [25, 99, 105, 34, 23, 20], ⟨579, true, (20639/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 37, 103, 110, 116, 58, 112], ⟨16, true, (23851/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 14, 105, 106, 18, 103, 35], ⟨346, true, (86367/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 94, 65, 102, 60, 53, 1], ⟨17, true, (151251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 95, 66, 103, 31, 84, 114], ⟨78, false, (515121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [11, 96, 67, 104, 20, 103], ⟨137, false, (14167/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [78, 5, 100, 103, 64, 65, 66], ⟨37, true, (98113/250000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (98113/250000)⟩, ⟨137, false, (14167/25000)⟩, ⟨78, false, (515121/1000000)⟩, ⟨17, true, (151251/1000000)⟩, ⟨346, true, (86367/500000)⟩, ⟨16, true, (23851/200000)⟩, ⟨579, true, (20639/200000)⟩, ⟨157, true, (57339/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [79, 6, 101, 104, 46, 33, 36], ⟨78, true, (5203/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [80, 7, 102, 105, 115, 63, 30], ⟨278, true, (20943/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [81, 8, 103, 106, 110, 30, 50], ⟨137, true, (49399/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [82, 9, 104, 107, 7, 62, 46], ⟨367, true, (10329/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [83, 10, 105, 108, 58, 30, 100], ⟨178, true, (75431/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [84, 11, 106, 109, 22, 63, 43], ⟨678, true, (34041/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [84, 1, 103, 13, 20, 11, 123], ⟨67, true, (113393/1000000)⟩⟩, ⟨.polynomial 59, [73, 88], ⟨39, true, (148899/500000)⟩⟩]
def state31 : List Endpoint := [⟨39, true, (148899/500000)⟩, ⟨67, true, (113393/1000000)⟩, ⟨678, true, (34041/200000)⟩, ⟨178, true, (75431/500000)⟩, ⟨367, true, (10329/62500)⟩, ⟨137, true, (49399/200000)⟩, ⟨278, true, (20943/100000)⟩, ⟨78, true, (5203/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨39, true, (148899/500000)⟩, ⟨67, true, (113393/1000000)⟩, ⟨678, true, (34041/200000)⟩, ⟨178, true, (75431/500000)⟩, ⟨367, true, (10329/62500)⟩, ⟨137, true, (49399/200000)⟩, ⟨278, true, (20943/100000)⟩, ⟨78, true, (5203/25000)⟩, ⟨37, true, (98113/250000)⟩, ⟨137, false, (14167/25000)⟩, ⟨78, false, (515121/1000000)⟩, ⟨17, true, (151251/1000000)⟩, ⟨346, true, (86367/500000)⟩, ⟨16, true, (23851/200000)⟩, ⟨579, true, (20639/200000)⟩, ⟨157, true, (57339/500000)⟩, ⟨57, true, (73933/500000)⟩, ⟨27, false, (535821/1000000)⟩, ⟨156, true, (8597/40000)⟩, ⟨467, true, (11711/100000)⟩, ⟨356, false, (141793/250000)⟩, ⟨56, true, (187013/1000000)⟩, ⟨478, true, (97339/1000000)⟩, ⟨169, true, (19163/200000)⟩, ⟨679, true, (82283/500000)⟩, ⟨167, true, (907/5000)⟩, ⟨569, true, (40403/200000)⟩, ⟨345, false, (551369/1000000)⟩, ⟨135, false, (216473/250000)⟩, ⟨79, true, (81061/500000)⟩, ⟨289, true, (48119/125000)⟩, ⟨235, true, (402929/1000000)⟩, ⟨235, false, (682211/1000000)⟩, ⟨38, true, (67409/200000)⟩, ⟨379, true, (88751/500000)⟩, ⟨47, true, (148113/1000000)⟩, ⟨347, true, (67969/500000)⟩, ⟨789, true, (14781/125000)⟩, ⟨369, true, (100291/1000000)⟩, ⟨59, true, (6389/50000)⟩, ⟨345, true, (33527/250000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 37, 39, 40, 42, 45, 47, 48, 50, 51, 60, 61, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [1, 65], ⟨35, true, (713243/1000000)⟩⟩, ⟨.polynomial 97, [89, 22, 81], ⟨25, true, (373013/1000000)⟩⟩, ⟨.polynomial 61, [89, 88, 14], ⟨34, true, (179367/500000)⟩⟩, ⟨.polynomial 62, [90, 16, 75], ⟨13, true, (61051/200000)⟩⟩, ⟨.polynomial 64, [20, 11, 68], ⟨58, true, (224493/500000)⟩⟩, ⟨.polynomial 1, [85, 83, 23], ⟨125, true, (16037/40000)⟩⟩, ⟨.polynomial 66, [85, 12, 70], ⟨258, true, (39543/100000)⟩⟩, ⟨.polynomial 67, [87, 83, 33], ⟨259, true, (77603/200000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (77603/200000)⟩, ⟨258, true, (39543/100000)⟩, ⟨125, true, (16037/40000)⟩, ⟨58, true, (224493/500000)⟩, ⟨13, true, (61051/200000)⟩, ⟨34, true, (179367/500000)⟩, ⟨25, true, (373013/1000000)⟩, ⟨35, true, (713243/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [86, 85, 33], ⟨127, true, (1837/5000)⟩⟩, ⟨.polynomial 69, [86, 85, 33], ⟨279, true, (175283/500000)⟩⟩, ⟨.polynomial 90, [83, 15, 25], ⟨135, true, (454673/1000000)⟩⟩, ⟨.polynomial 70, [84, 15, 76], ⟨356, true, (10977/31250)⟩⟩, ⟨.polynomial 91, [85, 46, 26], ⟨359, true, (373697/1000000)⟩⟩, ⟨.polynomial 71, [84, 82, 28], ⟨145, true, (150339/500000)⟩⟩, ⟨.polynomial 72, [85, 33, 79], ⟨456, true, (30311/100000)⟩⟩, ⟨.polynomial 98, [86, 83, 29], ⟨459, true, (57839/200000)⟩⟩]
def state33 : List Endpoint := [⟨459, true, (57839/200000)⟩, ⟨456, true, (30311/100000)⟩, ⟨145, true, (150339/500000)⟩, ⟨359, true, (373697/1000000)⟩, ⟨356, true, (10977/31250)⟩, ⟨135, true, (454673/1000000)⟩, ⟨279, true, (175283/500000)⟩, ⟨127, true, (1837/5000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [81, 80, 18], ⟨568, true, (71241/200000)⟩⟩, ⟨.polynomial 92, [81, 31, 54], ⟨589, true, (314443/1000000)⟩⟩, ⟨.polynomial 2, [17, 103, 14, 57, 75], ⟨15, true, (126369/1000000)⟩⟩, ⟨.polynomial 3, [18, 103, 106, 14, 77], ⟨56, true, (189807/1000000)⟩⟩, ⟨.polynomial 4, [19, 94, 53, 60, 80], ⟨358, true, (134293/1000000)⟩⟩, ⟨.polynomial 75, [54, 8, 21, 0, 80], ⟨389, true, (2966/15625)⟩⟩, ⟨.polynomial 5, [97, 92, 96, 8, 49], ⟨148, true, (62287/500000)⟩⟩, ⟨.polynomial 99, [21, 96, 22, 102, 55], ⟨57, true, (1851/12500)⟩⟩]
def state34 : List Endpoint := [⟨57, true, (1851/12500)⟩, ⟨148, true, (62287/500000)⟩, ⟨389, true, (2966/15625)⟩, ⟨358, true, (134293/1000000)⟩, ⟨56, true, (189807/1000000)⟩, ⟨15, true, (126369/1000000)⟩, ⟨589, true, (314443/1000000)⟩, ⟨568, true, (71241/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 8, [23, 90, 5, 11, 52], ⟨59, true, (65571/500000)⟩⟩, ⟨.polynomial 10, [19, 98, 104, 14, 57], ⟨157, true, (29159/250000)⟩⟩, ⟨.polynomial 94, [105, 13, 18, 99, 58], ⟨579, true, (103837/1000000)⟩⟩, ⟨.polynomial 12, [23, 93, 112, 16, 82], ⟨139, true, (4299/40000)⟩⟩, ⟨.polynomial 77, [108, 66, 104, 16, 69], ⟨569, true, (202679/1000000)⟩⟩, ⟨.polynomial 14, [62, 99, 24, 103, 78], ⟨48, true, (137751/1000000)⟩⟩, ⟨.polynomial 78, [110, 63, 13, 120, 23, 117, 89], ⟨268, true, (14477/125000)⟩⟩, ⟨.polynomial 100, [101, 39, 10, 66, 105, 7, 41], ⟨345, true, (136201/1000000)⟩⟩]
def state35 : List Endpoint := [⟨345, true, (136201/1000000)⟩, ⟨268, true, (14477/125000)⟩, ⟨48, true, (137751/1000000)⟩, ⟨569, true, (202679/1000000)⟩, ⟨139, true, (4299/40000)⟩, ⟨579, true, (103837/1000000)⟩, ⟨157, true, (29159/250000)⟩, ⟨59, true, (65571/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [119, 25, 116, 63, 65, 112, 94], ⟨368, true, (19129/125000)⟩⟩, ⟨.polynomial 80, [105, 25, 56, 64, 5, 113, 83], ⟨369, true, (25363/250000)⟩⟩, ⟨.polynomial 81, [56, 26, 101, 113, 102, 27, 85], ⟨789, true, (120569/1000000)⟩⟩, ⟨.polynomial 101, [110, 112, 104, 118, 71, 113, 44], ⟨246, true, (21887/200000)⟩⟩, ⟨.polynomial 102, [21, 8, 7, 111, 20, 108, 64], ⟨469, true, (171179/1000000)⟩⟩, ⟨.polynomial 20, [68, 106, 110, 119, 116, 112, 84], ⟨237, true, (108589/500000)⟩⟩, ⟨.polynomial 25, [37, 60, 17, 73, 71, 109, 92], ⟨347, true, (34617/250000)⟩⟩, ⟨.polynomial 26, [38, 107, 14, 0, 39, 110, 87], ⟨47, true, (149467/1000000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (149467/1000000)⟩, ⟨347, true, (34617/250000)⟩, ⟨237, true, (108589/500000)⟩, ⟨469, true, (171179/1000000)⟩, ⟨246, true, (21887/200000)⟩, ⟨789, true, (120569/1000000)⟩, ⟨369, true, (25363/250000)⟩, ⟨368, true, (19129/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨47, true, (149467/1000000)⟩, ⟨347, true, (34617/250000)⟩, ⟨237, true, (108589/500000)⟩, ⟨469, true, (171179/1000000)⟩, ⟨246, true, (21887/200000)⟩, ⟨789, true, (120569/1000000)⟩, ⟨369, true, (25363/250000)⟩, ⟨368, true, (19129/125000)⟩, ⟨345, true, (136201/1000000)⟩, ⟨268, true, (14477/125000)⟩, ⟨48, true, (137751/1000000)⟩, ⟨569, true, (202679/1000000)⟩, ⟨139, true, (4299/40000)⟩, ⟨579, true, (103837/1000000)⟩, ⟨157, true, (29159/250000)⟩, ⟨59, true, (65571/500000)⟩, ⟨57, true, (1851/12500)⟩, ⟨148, true, (62287/500000)⟩, ⟨389, true, (2966/15625)⟩, ⟨358, true, (134293/1000000)⟩, ⟨56, true, (189807/1000000)⟩, ⟨15, true, (126369/1000000)⟩, ⟨589, true, (314443/1000000)⟩, ⟨568, true, (71241/200000)⟩, ⟨359, true, (373697/1000000)⟩, ⟨356, true, (10977/31250)⟩, ⟨279, true, (175283/500000)⟩, ⟨127, true, (1837/5000)⟩, ⟨259, true, (77603/200000)⟩, ⟨258, true, (39543/100000)⟩, ⟨125, true, (16037/40000)⟩, ⟨13, true, (61051/200000)⟩, ⟨34, true, (179367/500000)⟩, ⟨35, true, (713243/1000000)⟩, ⟨39, true, (148899/500000)⟩, ⟨178, true, (75431/500000)⟩, ⟨367, true, (10329/62500)⟩, ⟨137, true, (49399/200000)⟩, ⟨78, true, (5203/25000)⟩, ⟨37, true, (98113/250000)⟩, ⟨17, true, (151251/1000000)⟩, ⟨27, false, (535821/1000000)⟩, ⟨356, false, (141793/250000)⟩, ⟨478, true, (97339/1000000)⟩, ⟨135, false, (216473/250000)⟩, ⟨79, true, (81061/500000)⟩, ⟨289, true, (48119/125000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 36, 37, 39, 40, 43, 44, 45, 47, 48, 51, 57, 60, 62, 68, 69, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 103, [29, 73, 46, 76, 28, 43, 50], ⟨247, true, (6429/40000)⟩⟩, ⟨.polynomial 31, [25, 90, 16, 8, 35, 24, 66], ⟨689, true, (184053/1000000)⟩⟩, ⟨.polynomial 95, [34, 15, 10, 47, 35, 75, 64], ⟨379, true, (182119/1000000)⟩⟩, ⟨.polynomial 35, [36, 72, 24, 21, 34, 25, 47], ⟨89, true, (215159/1000000)⟩⟩, ⟨.polynomial 82, [97, 24, 89], ⟨25, true, (375807/1000000)⟩⟩, ⟨.polynomial 104, [70, 97, 30], ⟨56, false, (429939/1000000)⟩⟩, ⟨.polynomial 39, [98, 95, 13], ⟨38, true, (42379/125000)⟩⟩, ⟨.polynomial 40, [23, 45, 77], ⟨58, true, (1123/2500)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (1123/2500)⟩, ⟨38, true, (42379/125000)⟩, ⟨56, false, (429939/1000000)⟩, ⟨25, true, (375807/1000000)⟩, ⟨89, true, (215159/1000000)⟩, ⟨379, true, (182119/1000000)⟩, ⟨689, true, (184053/1000000)⟩, ⟨247, true, (6429/40000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 83, [55, 93, 50], ⟨235, false, (681369/1000000)⟩⟩, ⟨.polynomial 41, [11, 93, 87], ⟨235, true, (201589/500000)⟩⟩, ⟨.polynomial 105, [14, 91, 13], ⟨249, true, (186807/500000)⟩⟩, ⟨.polynomial 84, [96, 92, 22], ⟨259, true, (388679/1000000)⟩⟩, ⟨.polynomial 46, [21, 93, 10], ⟨289, true, (392869/1000000)⟩⟩, ⟨.polynomial 96, [91, 50, 27], ⟨135, true, (456631/1000000)⟩⟩, ⟨.polynomial 48, [92, 11, 27], ⟨359, true, (94739/250000)⟩⟩, ⟨.polynomial 49, [29, 85, 50], ⟨158, true, (180249/500000)⟩⟩]
def state38 : List Endpoint := [⟨158, true, (180249/500000)⟩, ⟨359, true, (94739/250000)⟩, ⟨135, true, (456631/1000000)⟩, ⟨289, true, (392869/1000000)⟩, ⟨259, true, (388679/1000000)⟩, ⟨249, true, (186807/500000)⟩, ⟨235, true, (201589/500000)⟩, ⟨235, false, (681369/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 85, [86, 29, 21], ⟨589, true, (158703/500000)⟩⟩, ⟨.polynomial 86, [43, 58], ⟨79, true, (41737/250000)⟩⟩, ⟨.polynomial 52, [8, 75], ⟨234, true, (131239/1000000)⟩⟩, ⟨.polynomial 88, [27], ⟨135, false, (863799/1000000)⟩⟩, ⟨.polynomial 88, [6], ⟨345, false, (543369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 30, 110, 114, 21, 20, 64], ⟨467, true, (118879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [89, 31, 111, 115, 37, 10, 5], ⟨569, true, (205649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [90, 32, 112, 116, 63, 50, 58], ⟨167, true, (5853/31250)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (5853/31250)⟩, ⟨569, true, (205649/1000000)⟩, ⟨467, true, (118879/1000000)⟩, ⟨345, false, (543369/1000000)⟩, ⟨135, false, (863799/1000000)⟩, ⟨234, true, (131239/1000000)⟩, ⟨79, true, (41737/250000)⟩, ⟨589, true, (158703/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [91, 33, 113, 117, 6, 50, 29], ⟨679, true, (84439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [90, 50, 45, 117, 35, 104, 100], ⟨468, true, (110981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 51, 46, 118, 116, 38, 98], ⟨169, true, (48071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [92, 105, 43, 66, 37, 106, 102], ⟨478, true, (611/6250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 35, 117, 120, 61, 20], ⟨56, true, (94921/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 36, 118, 121, 94, 48], ⟨356, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 37, 119, 122, 51, 16, 14], ⟨156, true, (218541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [22, 109, 115, 33, 80, 99], ⟨27, false, (53563/100000)⟩⟩]
def state40 : List Endpoint := [⟨27, false, (53563/100000)⟩, ⟨156, true, (218541/1000000)⟩, ⟨356, false, (566733/1000000)⟩, ⟨56, true, (94921/500000)⟩, ⟨478, true, (611/6250)⟩, ⟨169, true, (48071/500000)⟩, ⟨468, true, (110981/1000000)⟩, ⟨679, true, (84439/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [23, 110, 116, 34, 27, 65], ⟨57, true, (37161/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [24, 111, 117, 35, 14, 90], ⟨247, false, (120933/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [25, 112, 118, 36, 93, 90], ⟨127, false, (696633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [26, 113, 119, 37, 65, 21], ⟨157, true, (117047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [27, 114, 120, 38, 24, 21], ⟨579, true, (52387/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [95, 43, 118, 125, 131, 68, 127], ⟨16, true, (119299/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 14, 120, 121, 19, 118, 39], ⟨346, true, (173141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 110, 75, 117, 70, 60, 1], ⟨17, true, (243/1600)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (243/1600)⟩, ⟨346, true, (173141/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨579, true, (52387/500000)⟩, ⟨157, true, (117047/1000000)⟩, ⟨127, false, (696633/1000000)⟩, ⟨247, false, (120933/250000)⟩, ⟨57, true, (37161/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨17, true, (243/1600)⟩, ⟨346, true, (173141/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨579, true, (52387/500000)⟩, ⟨157, true, (117047/1000000)⟩, ⟨247, false, (120933/250000)⟩, ⟨57, true, (37161/250000)⟩, ⟨27, false, (53563/100000)⟩, ⟨156, true, (218541/1000000)⟩, ⟨356, false, (566733/1000000)⟩, ⟨56, true, (94921/500000)⟩, ⟨478, true, (611/6250)⟩, ⟨169, true, (48071/500000)⟩, ⟨468, true, (110981/1000000)⟩, ⟨679, true, (84439/500000)⟩, ⟨167, true, (5853/31250)⟩, ⟨569, true, (205649/1000000)⟩, ⟨467, true, (118879/1000000)⟩, ⟨345, false, (543369/1000000)⟩, ⟨135, false, (863799/1000000)⟩, ⟨79, true, (41737/250000)⟩, ⟨158, true, (180249/500000)⟩, ⟨135, true, (456631/1000000)⟩, ⟨289, true, (392869/1000000)⟩, ⟨249, true, (186807/500000)⟩, ⟨235, true, (201589/500000)⟩, ⟨235, false, (681369/1000000)⟩, ⟨58, true, (1123/2500)⟩, ⟨38, true, (42379/125000)⟩, ⟨56, false, (429939/1000000)⟩, ⟨89, true, (215159/1000000)⟩, ⟨379, true, (182119/1000000)⟩, ⟨689, true, (184053/1000000)⟩, ⟨47, true, (149467/1000000)⟩, ⟨347, true, (34617/250000)⟩, ⟨789, true, (120569/1000000)⟩, ⟨369, true, (25363/250000)⟩, ⟨345, true, (136201/1000000)⟩, ⟨48, true, (137751/1000000)⟩, ⟨139, true, (4299/40000)⟩, ⟨59, true, (65571/500000)⟩, ⟨148, true, (62287/500000)⟩, ⟨568, true, (71241/200000)⟩, ⟨356, true, (10977/31250)⟩, ⟨258, true, (39543/100000)⟩, ⟨34, true, (179367/500000)⟩, ⟨35, true, (713243/1000000)⟩, ⟨39, true, (148899/500000)⟩, ⟨367, true, (10329/62500)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 45, 46, 48, 50, 52, 55, 57, 63, 65, 69, 72, 73, 74, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 73, 48, 80, 28, 62, 91], ⟨78, false, (514519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 74, 49, 81, 20, 80], ⟨137, false, (282521/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [56, 5, 77, 80, 47, 48, 49], ⟨37, true, (393743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [57, 6, 78, 81, 41, 30, 33], ⟨78, true, (10741/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [58, 7, 79, 82, 92, 48, 27], ⟨278, true, (53093/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [59, 8, 80, 83, 87, 27, 44], ⟨137, true, (62613/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [60, 9, 81, 84, 7, 49, 42], ⟨367, true, (16697/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [61, 10, 82, 85, 48, 28, 78], ⟨178, true, (76533/500000)⟩⟩]
def state42 : List Endpoint := [⟨178, true, (76533/500000)⟩, ⟨367, true, (16697/100000)⟩, ⟨137, true, (62613/250000)⟩, ⟨278, true, (53093/250000)⟩, ⟨78, true, (10741/50000)⟩, ⟨37, true, (393743/1000000)⟩, ⟨137, false, (282521/500000)⟩, ⟨78, false, (514519/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [62, 11, 83, 86, 21, 50, 40], ⟨678, true, (34813/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 1, 81, 13, 19, 11, 100], ⟨67, true, (114183/1000000)⟩⟩, ⟨.polynomial 59, [56, 66], ⟨39, true, (29841/100000)⟩⟩, ⟨.polynomial 60, [1, 84], ⟨35, true, (714033/1000000)⟩⟩, ⟨.polynomial 97, [107, 22, 99], ⟨25, true, (187921/500000)⟩⟩, ⟨.polynomial 61, [107, 106, 14], ⟨34, true, (359141/1000000)⟩⟩, ⟨.polynomial 62, [108, 16, 93], ⟨13, true, (305299/1000000)⟩⟩, ⟨.polynomial 64, [21, 11, 87], ⟨58, true, (28529/62500)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (28529/62500)⟩, ⟨13, true, (305299/1000000)⟩, ⟨34, true, (359141/1000000)⟩, ⟨25, true, (187921/500000)⟩, ⟨35, true, (714033/1000000)⟩, ⟨39, true, (29841/100000)⟩, ⟨67, true, (114183/1000000)⟩, ⟨678, true, (34813/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [103, 101, 24], ⟨125, true, (404541/1000000)⟩⟩, ⟨.polynomial 66, [103, 12, 89], ⟨258, true, (99593/250000)⟩⟩, ⟨.polynomial 67, [105, 101, 34], ⟨259, true, (391649/1000000)⟩⟩, ⟨.polynomial 68, [104, 103, 34], ⟨127, true, (23331/62500)⟩⟩, ⟨.polynomial 69, [104, 103, 34], ⟨279, true, (177439/500000)⟩⟩, ⟨.polynomial 90, [101, 15, 25], ⟨135, true, (460499/1000000)⟩⟩, ⟨.polynomial 70, [102, 15, 95], ⟨356, true, (35297/100000)⟩⟩, ⟨.polynomial 91, [103, 54, 26], ⟨359, true, (379893/1000000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (379893/1000000)⟩, ⟨356, true, (35297/100000)⟩, ⟨135, true, (460499/1000000)⟩, ⟨279, true, (177439/500000)⟩, ⟨127, true, (23331/62500)⟩, ⟨259, true, (391649/1000000)⟩, ⟨258, true, (99593/250000)⟩, ⟨125, true, (404541/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 71, [102, 100, 28], ⟨145, true, (303047/1000000)⟩⟩, ⟨.polynomial 72, [103, 42, 98], ⟨456, true, (304879/1000000)⟩⟩, ⟨.polynomial 98, [104, 101, 29], ⟨459, true, (145387/500000)⟩⟩, ⟨.polynomial 74, [100, 99, 18], ⟨568, true, (72013/200000)⟩⟩, ⟨.polynomial 92, [100, 31, 63], ⟨589, true, (318343/1000000)⟩⟩, ⟨.polynomial 2, [17, 121, 14, 69, 94], ⟨15, true, (25539/200000)⟩⟩, ⟨.polynomial 3, [18, 121, 124, 14, 96], ⟨56, true, (95579/500000)⟩⟩, ⟨.polynomial 4, [19, 112, 59, 68, 99], ⟨358, true, (33889/250000)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (33889/250000)⟩, ⟨56, true, (95579/500000)⟩, ⟨15, true, (25539/200000)⟩, ⟨589, true, (318343/1000000)⟩, ⟨568, true, (72013/200000)⟩, ⟨459, true, (145387/500000)⟩, ⟨456, true, (304879/1000000)⟩, ⟨145, true, (303047/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨358, true, (33889/250000)⟩, ⟨56, true, (95579/500000)⟩, ⟨15, true, (25539/200000)⟩, ⟨589, true, (318343/1000000)⟩, ⟨568, true, (72013/200000)⟩, ⟨459, true, (145387/500000)⟩, ⟨456, true, (304879/1000000)⟩, ⟨145, true, (303047/1000000)⟩, ⟨359, true, (379893/1000000)⟩, ⟨356, true, (35297/100000)⟩, ⟨135, true, (460499/1000000)⟩, ⟨279, true, (177439/500000)⟩, ⟨127, true, (23331/62500)⟩, ⟨259, true, (391649/1000000)⟩, ⟨258, true, (99593/250000)⟩, ⟨125, true, (404541/1000000)⟩, ⟨58, true, (28529/62500)⟩, ⟨13, true, (305299/1000000)⟩, ⟨34, true, (359141/1000000)⟩, ⟨25, true, (187921/500000)⟩, ⟨35, true, (714033/1000000)⟩, ⟨39, true, (29841/100000)⟩, ⟨178, true, (76533/500000)⟩, ⟨367, true, (16697/100000)⟩, ⟨137, true, (62613/250000)⟩, ⟨78, true, (10741/50000)⟩, ⟨37, true, (393743/1000000)⟩, ⟨137, false, (282521/500000)⟩, ⟨78, false, (514519/1000000)⟩, ⟨17, true, (243/1600)⟩, ⟨247, false, (120933/250000)⟩, ⟨27, false, (53563/100000)⟩, ⟨356, false, (566733/1000000)⟩, ⟨478, true, (611/6250)⟩, ⟨169, true, (48071/500000)⟩, ⟨569, true, (205649/1000000)⟩, ⟨345, false, (543369/1000000)⟩, ⟨135, false, (863799/1000000)⟩, ⟨79, true, (41737/250000)⟩, ⟨289, true, (392869/1000000)⟩, ⟨249, true, (186807/500000)⟩, ⟨235, true, (201589/500000)⟩, ⟨235, false, (681369/1000000)⟩, ⟨38, true, (42379/125000)⟩, ⟨56, false, (429939/1000000)⟩, ⟨47, true, (149467/1000000)⟩, ⟨347, true, (34617/250000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 37, 39, 41, 43, 44, 48, 50, 51, 52, 55, 56, 57, 58, 60, 61, 65, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 75, [43, 8, 21, 0, 65], ⟨389, true, (193601/1000000)⟩⟩, ⟨.polynomial 106, [87, 74, 41, 34, 31], ⟨489, true, (18677/200000)⟩⟩, ⟨.polynomial 5, [82, 77, 81, 9, 38], ⟨148, true, (63407/500000)⟩⟩, ⟨.polynomial 99, [22, 81, 23, 87, 45], ⟨57, true, (37189/250000)⟩⟩, ⟨.polynomial 8, [24, 76, 6, 12, 41], ⟨59, true, (26607/200000)⟩⟩, ⟨.polynomial 10, [20, 83, 89, 15, 47], ⟨157, true, (118069/1000000)⟩⟩, ⟨.polynomial 94, [90, 14, 19, 84, 48], ⟨579, true, (105307/1000000)⟩⟩, ⟨.polynomial 12, [24, 79, 97, 17, 68], ⟨139, true, (21661/200000)⟩⟩]
def state46 : List Endpoint := [⟨139, true, (21661/200000)⟩, ⟨579, true, (105307/1000000)⟩, ⟨157, true, (118069/1000000)⟩, ⟨59, true, (26607/200000)⟩, ⟨57, true, (37189/250000)⟩, ⟨148, true, (63407/500000)⟩, ⟨489, true, (18677/200000)⟩, ⟨389, true, (193601/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 107, [100, 12, 97, 17, 52], ⟨368, true, (38559/250000)⟩⟩, ⟨.polynomial 14, [52, 84, 25, 88, 64], ⟨48, true, (139409/1000000)⟩⟩, ⟨.polynomial 78, [95, 53, 14, 105, 24, 102, 75], ⟨268, true, (116751/1000000)⟩⟩, ⟨.polynomial 100, [86, 37, 11, 56, 90, 7, 39], ⟨345, true, (34359/250000)⟩⟩, ⟨.polynomial 80, [89, 25, 46, 53, 4, 97, 68], ⟨369, true, (20427/200000)⟩⟩, ⟨.polynomial 81, [46, 26, 11, 97, 86, 27, 70], ⟨789, true, (121769/1000000)⟩⟩, ⟨.polynomial 101, [94, 96, 88, 102, 60, 97, 41], ⟨246, true, (110169/1000000)⟩⟩, ⟨.polynomial 102, [21, 7, 50, 95, 20, 92, 52], ⟨469, true, (86891/500000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (86891/500000)⟩, ⟨246, true, (110169/1000000)⟩, ⟨789, true, (121769/1000000)⟩, ⟨369, true, (20427/200000)⟩, ⟨345, true, (34359/250000)⟩, ⟨268, true, (116751/1000000)⟩, ⟨48, true, (139409/1000000)⟩, ⟨368, true, (38559/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [57, 90, 94, 103, 100, 96, 69], ⟨237, true, (217219/1000000)⟩⟩, ⟨.polynomial 25, [37, 50, 17, 62, 60, 93, 77], ⟨347, true, (69769/500000)⟩⟩, ⟨.polynomial 26, [38, 91, 13, 0, 39, 94, 72], ⟨47, true, (150179/1000000)⟩⟩, ⟨.polynomial 103, [33, 92, 58, 95, 32, 52, 69], ⟨247, true, (162951/1000000)⟩⟩, ⟨.polynomial 31, [28, 109, 15, 11, 41, 24, 85], ⟨689, true, (186793/1000000)⟩⟩, ⟨.polynomial 95, [39, 14, 9, 59, 41, 94, 83], ⟨379, true, (11519/62500)⟩⟩, ⟨.polynomial 35, [42, 91, 24, 21, 39, 25, 59], ⟨89, true, (218009/1000000)⟩⟩, ⟨.polynomial 82, [116, 24, 108], ⟨25, true, (188579/500000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (188579/500000)⟩, ⟨89, true, (218009/1000000)⟩, ⟨379, true, (11519/62500)⟩, ⟨689, true, (186793/1000000)⟩, ⟨247, true, (162951/1000000)⟩, ⟨47, true, (150179/1000000)⟩, ⟨347, true, (69769/500000)⟩, ⟨237, true, (217219/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 104, [89, 116, 33], ⟨56, false, (428233/1000000)⟩⟩, ⟨.polynomial 39, [117, 114, 16], ⟨38, true, (85059/250000)⟩⟩, ⟨.polynomial 40, [22, 51, 96], ⟨58, true, (7134/15625)⟩⟩, ⟨.polynomial 83, [74, 112, 59], ⟨235, false, (68093/100000)⟩⟩, ⟨.polynomial 41, [11, 112, 106], ⟨235, true, (403219/1000000)⟩⟩, ⟨.polynomial 105, [14, 110, 13], ⟨249, true, (376951/1000000)⟩⟩, ⟨.polynomial 46, [19, 111, 9], ⟨289, true, (6196/15625)⟩⟩, ⟨.polynomial 96, [109, 55, 25], ⟨135, true, (461521/1000000)⟩⟩]
def state49 : List Endpoint := [⟨135, true, (461521/1000000)⟩, ⟨289, true, (6196/15625)⟩, ⟨249, true, (376951/1000000)⟩, ⟨235, true, (403219/1000000)⟩, ⟨235, false, (68093/100000)⟩, ⟨58, true, (7134/15625)⟩, ⟨38, true, (85059/250000)⟩, ⟨56, false, (428233/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 48, [110, 10, 25], ⟨359, true, (382611/1000000)⟩⟩, ⟨.polynomial 49, [27, 103, 55], ⟨158, true, (72827/200000)⟩⟩, ⟨.polynomial 85, [104, 27, 20], ⟨589, true, (80019/250000)⟩⟩, ⟨.polynomial 86, [46, 66], ⟨79, true, (42267/250000)⟩⟩, ⟨.polynomial 52, [7, 93], ⟨234, true, (131253/1000000)⟩⟩, ⟨.polynomial 88, [25], ⟨135, false, (215641/250000)⟩⟩, ⟨.polynomial 88, [6], ⟨345, false, (538479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 28, 128, 132, 20, 19, 72], ⟨467, true, (14969/125000)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (14969/125000)⟩, ⟨345, false, (538479/1000000)⟩, ⟨135, false, (215641/250000)⟩, ⟨234, true, (131253/1000000)⟩, ⟨79, true, (42267/250000)⟩, ⟨589, true, (80019/250000)⟩, ⟨158, true, (72827/200000)⟩, ⟨359, true, (382611/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨467, true, (14969/125000)⟩, ⟨345, false, (538479/1000000)⟩, ⟨135, false, (215641/250000)⟩, ⟨234, true, (131253/1000000)⟩, ⟨79, true, (42267/250000)⟩, ⟨589, true, (80019/250000)⟩, ⟨158, true, (72827/200000)⟩, ⟨359, true, (382611/1000000)⟩, ⟨135, true, (461521/1000000)⟩, ⟨289, true, (6196/15625)⟩, ⟨249, true, (376951/1000000)⟩, ⟨235, true, (403219/1000000)⟩, ⟨235, false, (68093/100000)⟩, ⟨58, true, (7134/15625)⟩, ⟨38, true, (85059/250000)⟩, ⟨56, false, (428233/1000000)⟩, ⟨25, true, (188579/500000)⟩, ⟨89, true, (218009/1000000)⟩, ⟨379, true, (11519/62500)⟩, ⟨689, true, (186793/1000000)⟩, ⟨47, true, (150179/1000000)⟩, ⟨347, true, (69769/500000)⟩, ⟨237, true, (217219/1000000)⟩, ⟨789, true, (121769/1000000)⟩, ⟨369, true, (20427/200000)⟩, ⟨345, true, (34359/250000)⟩, ⟨268, true, (116751/1000000)⟩, ⟨48, true, (139409/1000000)⟩, ⟨368, true, (38559/250000)⟩, ⟨139, true, (21661/200000)⟩, ⟨59, true, (26607/200000)⟩, ⟨57, true, (37189/250000)⟩, ⟨148, true, (63407/500000)⟩, ⟨358, true, (33889/250000)⟩, ⟨56, true, (95579/500000)⟩, ⟨15, true, (25539/200000)⟩, ⟨568, true, (72013/200000)⟩, ⟨356, true, (35297/100000)⟩, ⟨279, true, (177439/500000)⟩, ⟨127, true, (23331/62500)⟩, ⟨259, true, (391649/1000000)⟩, ⟨258, true, (99593/250000)⟩, ⟨125, true, (404541/1000000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨34, true, (359141/1000000)⟩, ⟨35, true, (714033/1000000)⟩, ⟨39, true, (29841/100000)⟩, ⟨178, true, (76533/500000)⟩, ⟨367, true, (16697/100000)⟩, ⟨37, true, (393743/1000000)⟩, ⟨17, true, (243/1600)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 40, 41, 42, 44, 49, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 66, 69, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [71, 26, 93, 97, 30, 40, 5], ⟨569, true, (207853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 27, 94, 98, 51, 40, 48], ⟨167, true, (2957/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 28, 95, 99, 6, 40, 25], ⟨679, true, (170873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 40, 37, 99, 30, 86, 82], ⟨468, true, (55869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 41, 38, 100, 98, 33, 80], ⟨169, true, (48173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 87, 36, 54, 32, 88, 84], ⟨478, true, (97937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [74, 34, 99, 102, 51, 19], ⟨56, true, (23897/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [75, 35, 100, 103, 76, 40], ⟨356, false, (566527/1000000)⟩⟩]
def state51 : List Endpoint := [⟨356, false, (566527/1000000)⟩, ⟨56, true, (23897/125000)⟩, ⟨478, true, (97937/1000000)⟩, ⟨169, true, (48173/500000)⟩, ⟨468, true, (55869/500000)⟩, ⟨679, true, (170873/1000000)⟩, ⟨167, true, (2957/15625)⟩, ⟨569, true, (207853/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 36, 101, 104, 43, 16, 14], ⟨156, true, (220827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [21, 91, 97, 31, 62, 81], ⟨27, false, (535531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 92, 98, 32, 26, 55], ⟨57, true, (18629/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [23, 93, 99, 33, 14, 72], ⟨247, false, (483597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [24, 94, 100, 34, 75, 72], ⟨127, false, (21767/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [25, 95, 101, 35, 55, 21], ⟨157, true, (29571/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [26, 96, 102, 36, 54, 21], ⟨579, true, (52873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [77, 39, 100, 107, 113, 58, 109], ⟨16, true, (23861/200000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (23861/200000)⟩, ⟨579, true, (52873/500000)⟩, ⟨157, true, (29571/250000)⟩, ⟨127, false, (21767/31250)⟩, ⟨247, false, (483597/1000000)⟩, ⟨57, true, (18629/125000)⟩, ⟨27, false, (535531/1000000)⟩, ⟨156, true, (220827/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 14, 102, 103, 19, 100, 37], ⟨346, true, (1733/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 92, 65, 99, 60, 52, 1], ⟨17, true, (15231/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 93, 66, 100, 32, 82, 111], ⟨78, false, (514191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [11, 94, 67, 101, 21, 100], ⟨137, false, (70513/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [76, 5, 97, 100, 64, 65, 66], ⟨37, true, (39447/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [77, 6, 98, 101, 48, 34, 38], ⟨78, true, (217847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [78, 7, 99, 102, 112, 63, 31], ⟨278, true, (213683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [79, 8, 100, 103, 107, 31, 52], ⟨137, true, (31573/125000)⟩⟩]
def state53 : List Endpoint := [⟨137, true, (31573/125000)⟩, ⟨278, true, (213683/1000000)⟩, ⟨78, true, (217847/1000000)⟩, ⟨37, true, (39447/100000)⟩, ⟨137, false, (70513/125000)⟩, ⟨78, false, (514191/1000000)⟩, ⟨17, true, (15231/100000)⟩, ⟨346, true, (1733/10000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [80, 9, 101, 104, 7, 61, 48], ⟨367, true, (83943/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [81, 10, 102, 105, 57, 31, 98], ⟨178, true, (154357/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [82, 11, 103, 106, 22, 62, 45], ⟨678, true, (17583/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [82, 1, 101, 13, 20, 11, 120], ⟨67, true, (11459/100000)⟩⟩, ⟨.polynomial 59, [73, 86], ⟨39, true, (298741/1000000)⟩⟩, ⟨.polynomial 60, [1, 104], ⟨35, true, (17861/25000)⟩⟩, ⟨.polynomial 97, [127, 23, 119], ⟨25, true, (47147/125000)⟩⟩, ⟨.polynomial 61, [127, 126, 14], ⟨34, true, (3593/10000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (3593/10000)⟩, ⟨25, true, (47147/125000)⟩, ⟨35, true, (17861/25000)⟩, ⟨39, true, (298741/1000000)⟩, ⟨67, true, (11459/100000)⟩, ⟨678, true, (17583/100000)⟩, ⟨178, true, (154357/1000000)⟩, ⟨367, true, (83943/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨34, true, (3593/10000)⟩, ⟨25, true, (47147/125000)⟩, ⟨35, true, (17861/25000)⟩, ⟨39, true, (298741/1000000)⟩, ⟨678, true, (17583/100000)⟩, ⟨178, true, (154357/1000000)⟩, ⟨367, true, (83943/500000)⟩, ⟨137, true, (31573/125000)⟩, ⟨278, true, (213683/1000000)⟩, ⟨78, true, (217847/1000000)⟩, ⟨37, true, (39447/100000)⟩, ⟨137, false, (70513/125000)⟩, ⟨78, false, (514191/1000000)⟩, ⟨17, true, (15231/100000)⟩, ⟨16, true, (23861/200000)⟩, ⟨579, true, (52873/500000)⟩, ⟨157, true, (29571/250000)⟩, ⟨247, false, (483597/1000000)⟩, ⟨57, true, (18629/125000)⟩, ⟨27, false, (535531/1000000)⟩, ⟨156, true, (220827/1000000)⟩, ⟨356, false, (566527/1000000)⟩, ⟨478, true, (97937/1000000)⟩, ⟨169, true, (48173/500000)⟩, ⟨679, true, (170873/1000000)⟩, ⟨167, true, (2957/15625)⟩, ⟨569, true, (207853/1000000)⟩, ⟨467, true, (14969/125000)⟩, ⟨345, false, (538479/1000000)⟩, ⟨135, false, (215641/250000)⟩, ⟨79, true, (42267/250000)⟩, ⟨289, true, (6196/15625)⟩, ⟨249, true, (376951/1000000)⟩, ⟨235, true, (403219/1000000)⟩, ⟨235, false, (68093/100000)⟩, ⟨38, true, (85059/250000)⟩, ⟨56, false, (428233/1000000)⟩, ⟨379, true, (11519/62500)⟩, ⟨47, true, (150179/1000000)⟩, ⟨347, true, (69769/500000)⟩, ⟨789, true, (121769/1000000)⟩, ⟨345, true, (34359/250000)⟩, ⟨59, true, (26607/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 36, 41, 42, 43, 44, 46, 47, 50, 52, 53, 55, 57, 62, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [87, 14, 72], ⟨13, true, (61061/200000)⟩⟩, ⟨.polynomial 64, [19, 10, 66], ⟨58, true, (459879/1000000)⟩⟩, ⟨.polynomial 1, [82, 80, 22], ⟨125, true, (406827/1000000)⟩⟩, ⟨.polynomial 66, [82, 11, 68], ⟨258, true, (399683/1000000)⟩⟩, ⟨.polynomial 67, [84, 80, 30], ⟨259, true, (393853/1000000)⟩⟩, ⟨.polynomial 68, [83, 82, 30], ⟨127, true, (23453/62500)⟩⟩, ⟨.polynomial 69, [83, 82, 30], ⟨279, true, (356873/1000000)⟩⟩, ⟨.polynomial 90, [80, 14, 23], ⟨135, true, (115967/250000)⟩⟩]
def state55 : List Endpoint := [⟨135, true, (115967/250000)⟩, ⟨279, true, (356873/1000000)⟩, ⟨127, true, (23453/62500)⟩, ⟨259, true, (393853/1000000)⟩, ⟨258, true, (399683/1000000)⟩, ⟨125, true, (406827/1000000)⟩, ⟨58, true, (459879/1000000)⟩, ⟨13, true, (61061/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [81, 14, 74], ⟨356, true, (176943/500000)⟩⟩, ⟨.polynomial 91, [82, 46, 24], ⟨359, true, (7661/20000)⟩⟩, ⟨.polynomial 71, [81, 79, 26], ⟨145, true, (76071/250000)⟩⟩, ⟨.polynomial 72, [82, 38, 77], ⟨456, true, (38219/125000)⟩⟩, ⟨.polynomial 98, [83, 80, 27], ⟨459, true, (145873/500000)⟩⟩, ⟨.polynomial 74, [79, 78, 17], ⟨568, true, (36183/100000)⟩⟩, ⟨.polynomial 92, [79, 29, 54], ⟨589, true, (64103/200000)⟩⟩, ⟨.polynomial 2, [17, 100, 14, 57, 73], ⟨15, true, (25687/200000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (25687/200000)⟩, ⟨589, true, (64103/200000)⟩, ⟨568, true, (36183/100000)⟩, ⟨459, true, (145873/500000)⟩, ⟨456, true, (38219/125000)⟩, ⟨145, true, (76071/250000)⟩, ⟨359, true, (7661/20000)⟩, ⟨356, true, (176943/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 3, [18, 100, 103, 14, 75], ⟨56, true, (95891/500000)⟩⟩, ⟨.polynomial 4, [19, 91, 52, 58, 78], ⟨358, true, (27261/200000)⟩⟩, ⟨.polynomial 75, [53, 8, 21, 0, 78], ⟨389, true, (9783/50000)⟩⟩, ⟨.polynomial 106, [100, 87, 51, 41, 36], ⟨489, true, (5889/62500)⟩⟩, ⟨.polynomial 5, [95, 90, 94, 9, 48], ⟨148, true, (128179/1000000)⟩⟩, ⟨.polynomial 99, [22, 94, 23, 100, 55], ⟨57, true, (14909/100000)⟩⟩, ⟨.polynomial 8, [24, 89, 6, 12, 51], ⟨59, true, (26813/200000)⟩⟩, ⟨.polynomial 10, [20, 96, 102, 15, 57], ⟨157, true, (118917/1000000)⟩⟩]
def state57 : List Endpoint := [⟨157, true, (118917/1000000)⟩, ⟨59, true, (26813/200000)⟩, ⟨57, true, (14909/100000)⟩, ⟨148, true, (128179/1000000)⟩, ⟨489, true, (5889/62500)⟩, ⟨389, true, (9783/50000)⟩, ⟨358, true, (27261/200000)⟩, ⟨56, true, (95891/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [103, 14, 19, 97, 58], ⟨579, true, (106107/1000000)⟩⟩, ⟨.polynomial 12, [24, 92, 110, 17, 81], ⟨139, true, (108783/1000000)⟩⟩, ⟨.polynomial 107, [113, 12, 110, 17, 62], ⟨368, true, (155433/1000000)⟩⟩, ⟨.polynomial 14, [62, 97, 25, 101, 78], ⟨48, true, (140219/1000000)⟩⟩, ⟨.polynomial 78, [108, 63, 14, 118, 24, 115, 88], ⟨268, true, (58603/500000)⟩⟩, ⟨.polynomial 100, [99, 39, 11, 67, 103, 7, 41], ⟨345, true, (69061/500000)⟩⟩, ⟨.polynomial 80, [102, 25, 53, 63, 4, 110, 82], ⟨369, true, (51269/500000)⟩⟩, ⟨.polynomial 81, [53, 26, 11, 110, 99, 27, 84], ⟨789, true, (15309/125000)⟩⟩]
def state58 : List Endpoint := [⟨789, true, (15309/125000)⟩, ⟨369, true, (51269/500000)⟩, ⟨345, true, (69061/500000)⟩, ⟨268, true, (58603/500000)⟩, ⟨48, true, (140219/1000000)⟩, ⟨368, true, (155433/1000000)⟩, ⟨139, true, (108783/1000000)⟩, ⟨579, true, (106107/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 101, [107, 109, 101, 115, 71, 110, 43], ⟨246, true, (1727/15625)⟩⟩, ⟨.polynomial 102, [21, 7, 59, 108, 20, 105, 62], ⟨469, true, (87767/500000)⟩⟩, ⟨.polynomial 20, [67, 103, 107, 116, 113, 109, 83], ⟨237, true, (108613/500000)⟩⟩, ⟨.polynomial 25, [37, 57, 17, 73, 70, 106, 90], ⟨347, true, (140097/1000000)⟩⟩, ⟨.polynomial 26, [38, 104, 13, 0, 39, 107, 86], ⟨47, true, (75281/500000)⟩⟩, ⟨.polynomial 103, [33, 105, 68, 108, 32, 59, 83], ⟨247, true, (82021/500000)⟩⟩, ⟨.polynomial 31, [28, 122, 15, 11, 41, 24, 98], ⟨689, true, (94117/500000)⟩⟩, ⟨.polynomial 95, [39, 14, 9, 69, 41, 107, 96], ⟨379, true, (18539/100000)⟩⟩]
def state59 : List Endpoint := [⟨379, true, (18539/100000)⟩, ⟨689, true, (94117/500000)⟩, ⟨247, true, (82021/500000)⟩, ⟨47, true, (75281/500000)⟩, ⟨347, true, (140097/1000000)⟩, ⟨237, true, (108613/500000)⟩, ⟨469, true, (87767/500000)⟩, ⟨246, true, (1727/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨379, true, (18539/100000)⟩, ⟨689, true, (94117/500000)⟩, ⟨247, true, (82021/500000)⟩, ⟨47, true, (75281/500000)⟩, ⟨347, true, (140097/1000000)⟩, ⟨237, true, (108613/500000)⟩, ⟨469, true, (87767/500000)⟩, ⟨246, true, (1727/15625)⟩, ⟨789, true, (15309/125000)⟩, ⟨369, true, (51269/500000)⟩, ⟨345, true, (69061/500000)⟩, ⟨268, true, (58603/500000)⟩, ⟨48, true, (140219/1000000)⟩, ⟨368, true, (155433/1000000)⟩, ⟨139, true, (108783/1000000)⟩, ⟨579, true, (106107/1000000)⟩, ⟨157, true, (118917/1000000)⟩, ⟨59, true, (26813/200000)⟩, ⟨57, true, (14909/100000)⟩, ⟨148, true, (128179/1000000)⟩, ⟨389, true, (9783/50000)⟩, ⟨358, true, (27261/200000)⟩, ⟨56, true, (95891/500000)⟩, ⟨15, true, (25687/200000)⟩, ⟨589, true, (64103/200000)⟩, ⟨568, true, (36183/100000)⟩, ⟨356, true, (176943/500000)⟩, ⟨279, true, (356873/1000000)⟩, ⟨127, true, (23453/62500)⟩, ⟨259, true, (393853/1000000)⟩, ⟨258, true, (399683/1000000)⟩, ⟨125, true, (406827/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨34, true, (3593/10000)⟩, ⟨35, true, (17861/25000)⟩, ⟨39, true, (298741/1000000)⟩, ⟨178, true, (154357/1000000)⟩, ⟨367, true, (83943/500000)⟩, ⟨137, true, (31573/125000)⟩, ⟨78, true, (217847/1000000)⟩, ⟨37, true, (39447/100000)⟩, ⟨17, true, (15231/100000)⟩, ⟨16, true, (23861/200000)⟩, ⟨27, false, (535531/1000000)⟩, ⟨356, false, (566527/1000000)⟩, ⟨478, true, (97937/1000000)⟩, ⟨135, false, (215641/250000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 31, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 46, 47, 49, 50, 53, 54, 59, 61, 62, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [34, 68, 23, 20, 32, 24, 46], ⟨89, true, (219609/1000000)⟩⟩, ⟨.polynomial 82, [93, 23, 85], ⟨25, true, (188891/500000)⟩⟩, ⟨.polynomial 104, [66, 93, 28], ⟨56, false, (427317/1000000)⟩⟩, ⟨.polynomial 39, [94, 91, 16], ⟨38, true, (341433/1000000)⟩⟩, ⟨.polynomial 40, [22, 43, 73], ⟨58, true, (459937/1000000)⟩⟩, ⟨.polynomial 83, [52, 89, 49], ⟨235, false, (170181/250000)⟩⟩, ⟨.polynomial 41, [11, 89, 83], ⟨235, true, (201613/500000)⟩⟩, ⟨.polynomial 105, [14, 87, 13], ⟨249, true, (189531/500000)⟩⟩]
def state60 : List Endpoint := [⟨249, true, (189531/500000)⟩, ⟨235, true, (201613/500000)⟩, ⟨235, false, (170181/250000)⟩, ⟨58, true, (459937/1000000)⟩, ⟨38, true, (341433/1000000)⟩, ⟨56, false, (427317/1000000)⟩, ⟨25, true, (188891/500000)⟩, ⟨89, true, (219609/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 46, [19, 88, 9], ⟨289, true, (9961/25000)⟩⟩, ⟨.polynomial 96, [86, 47, 25], ⟨135, true, (464501/1000000)⟩⟩, ⟨.polynomial 48, [87, 10, 25], ⟨359, true, (384497/1000000)⟩⟩, ⟨.polynomial 49, [27, 80, 47], ⟨158, true, (183137/500000)⟩⟩, ⟨.polynomial 85, [81, 27, 20], ⟨589, true, (321579/1000000)⟩⟩, ⟨.polynomial 86, [40, 56], ⟨79, true, (170053/1000000)⟩⟩, ⟨.polynomial 52, [7, 71], ⟨234, true, (26251/200000)⟩⟩, ⟨.polynomial 88, [25], ⟨135, false, (430939/500000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (430939/500000)⟩, ⟨234, true, (26251/200000)⟩, ⟨79, true, (170053/1000000)⟩, ⟨589, true, (321579/1000000)⟩, ⟨158, true, (183137/500000)⟩, ⟨359, true, (384497/1000000)⟩, ⟨135, true, (464501/1000000)⟩, ⟨289, true, (9961/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 88, [6], ⟨345, false, (535499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 28, 105, 109, 20, 19, 62], ⟨467, true, (120169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [84, 29, 106, 110, 35, 47, 5], ⟨569, true, (5229/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 30, 107, 111, 60, 47, 55], ⟨167, true, (190081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [86, 31, 108, 112, 6, 47, 28], ⟨679, true, (171891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 47, 43, 112, 33, 99, 95], ⟨468, true, (56057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 48, 44, 113, 111, 36, 93], ⟨169, true, (48231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [87, 100, 41, 63, 35, 101, 97], ⟨478, true, (98023/1000000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (98023/1000000)⟩, ⟨169, true, (48231/500000)⟩, ⟨468, true, (56057/500000)⟩, ⟨679, true, (171891/1000000)⟩, ⟨167, true, (190081/1000000)⟩, ⟨569, true, (5229/25000)⟩, ⟨467, true, (120169/1000000)⟩, ⟨345, false, (535499/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 37, 112, 115, 58, 19], ⟨56, true, (191791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [88, 38, 113, 116, 89, 46], ⟨356, false, (113281/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 39, 114, 117, 49, 16, 14], ⟨156, true, (222161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [21, 104, 110, 32, 76, 94], ⟨27, false, (133871/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 105, 111, 33, 26, 62], ⟨57, true, (74609/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [23, 106, 112, 34, 14, 86], ⟨247, false, (241767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [24, 107, 113, 35, 88, 86], ⟨127, false, (348251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [25, 108, 114, 36, 62, 21], ⟨157, true, (372/3125)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (372/3125)⟩, ⟨127, false, (348251/500000)⟩, ⟨247, false, (241767/500000)⟩, ⟨57, true, (74609/500000)⟩, ⟨27, false, (133871/250000)⟩, ⟨156, true, (222161/1000000)⟩, ⟨356, false, (113281/200000)⟩, ⟨56, true, (191791/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [26, 109, 115, 37, 61, 21], ⟨579, true, (106337/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 13, 114, 115, 18, 112, 37], ⟨346, true, (86689/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 104, 71, 111, 66, 57, 76], ⟨17, true, (152551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 105, 72, 112, 31, 94, 123], ⟨78, false, (256959/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 106, 73, 113, 20, 112], ⟨137, false, (563579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [89, 4, 109, 112, 70, 71, 72], ⟨37, true, (197427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [90, 5, 110, 113, 50, 33, 37], ⟨78, true, (5483/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [91, 6, 111, 114, 124, 69, 30], ⟨278, true, (214319/1000000)⟩⟩]
def state64 : List Endpoint := [⟨278, true, (214319/1000000)⟩, ⟨78, true, (5483/25000)⟩, ⟨37, true, (197427/500000)⟩, ⟨137, false, (563579/1000000)⟩, ⟨78, false, (256959/500000)⟩, ⟨17, true, (152551/1000000)⟩, ⟨346, true, (86689/500000)⟩, ⟨579, true, (106337/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨278, true, (214319/1000000)⟩, ⟨78, true, (5483/25000)⟩, ⟨37, true, (197427/500000)⟩, ⟨137, false, (563579/1000000)⟩, ⟨78, false, (256959/500000)⟩, ⟨17, true, (152551/1000000)⟩, ⟨346, true, (86689/500000)⟩, ⟨579, true, (106337/1000000)⟩, ⟨157, true, (372/3125)⟩, ⟨247, false, (241767/500000)⟩, ⟨57, true, (74609/500000)⟩, ⟨27, false, (133871/250000)⟩, ⟨156, true, (222161/1000000)⟩, ⟨356, false, (113281/200000)⟩, ⟨56, true, (191791/1000000)⟩, ⟨478, true, (98023/1000000)⟩, ⟨169, true, (48231/500000)⟩, ⟨468, true, (56057/500000)⟩, ⟨679, true, (171891/1000000)⟩, ⟨167, true, (190081/1000000)⟩, ⟨569, true, (5229/25000)⟩, ⟨467, true, (120169/1000000)⟩, ⟨345, false, (535499/1000000)⟩, ⟨135, false, (430939/500000)⟩, ⟨234, true, (26251/200000)⟩, ⟨79, true, (170053/1000000)⟩, ⟨158, true, (183137/500000)⟩, ⟨135, true, (464501/1000000)⟩, ⟨289, true, (9961/25000)⟩, ⟨249, true, (189531/500000)⟩, ⟨235, true, (201613/500000)⟩, ⟨235, false, (170181/250000)⟩, ⟨38, true, (341433/1000000)⟩, ⟨56, false, (427317/1000000)⟩, ⟨379, true, (18539/100000)⟩, ⟨689, true, (94117/500000)⟩, ⟨47, true, (75281/500000)⟩, ⟨347, true, (140097/1000000)⟩, ⟨789, true, (15309/125000)⟩, ⟨369, true, (51269/500000)⟩, ⟨345, true, (69061/500000)⟩, ⟨139, true, (108783/1000000)⟩, ⟨59, true, (26813/200000)⟩, ⟨148, true, (128179/1000000)⟩, ⟨568, true, (36183/100000)⟩, ⟨356, true, (176943/500000)⟩, ⟨13, true, (61061/200000)⟩, ⟨35, true, (17861/25000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 37, 40, 41, 43, 44, 48, 49, 50, 54, 57, 59, 65, 66, 72, 74, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [54, 7, 74, 77, 81, 27, 41], ⟨137, true, (50773/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [55, 8, 75, 78, 7, 46, 40], ⟨367, true, (168407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 9, 76, 79, 45, 28, 72], ⟨178, true, (155133/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [57, 10, 77, 80, 20, 47, 38], ⟨678, true, (44173/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 1, 75, 12, 18, 52, 94], ⟨67, true, (287/2500)⟩⟩, ⟨.polynomial 59, [52, 61], ⟨39, true, (298911/1000000)⟩⟩, ⟨.polynomial 60, [1, 78], ⟨35, true, (14293/20000)⟩⟩, ⟨.polynomial 97, [101, 21, 93], ⟨25, true, (377791/1000000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (377791/1000000)⟩, ⟨35, true, (14293/20000)⟩, ⟨39, true, (298911/1000000)⟩, ⟨67, true, (287/2500)⟩, ⟨678, true, (44173/250000)⟩, ⟨178, true, (155133/1000000)⟩, ⟨367, true, (168407/1000000)⟩, ⟨137, true, (50773/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [101, 100, 14], ⟨34, true, (179689/500000)⟩⟩, ⟨.polynomial 64, [19, 10, 80], ⟨58, true, (230769/500000)⟩⟩, ⟨.polynomial 1, [96, 94, 22], ⟨125, true, (408161/1000000)⟩⟩, ⟨.polynomial 66, [96, 11, 82], ⟨258, true, (400319/1000000)⟩⟩, ⟨.polynomial 67, [98, 94, 32], ⟨259, true, (9879/25000)⟩⟩, ⟨.polynomial 68, [97, 96, 32], ⟨127, true, (376081/1000000)⟩⟩, ⟨.polynomial 69, [97, 96, 32], ⟨279, true, (357891/1000000)⟩⟩, ⟨.polynomial 90, [94, 14, 23], ⟨135, true, (93181/200000)⟩⟩]
def state66 : List Endpoint := [⟨135, true, (93181/200000)⟩, ⟨279, true, (357891/1000000)⟩, ⟨127, true, (376081/1000000)⟩, ⟨259, true, (9879/25000)⟩, ⟨258, true, (400319/1000000)⟩, ⟨125, true, (408161/1000000)⟩, ⟨58, true, (230769/500000)⟩, ⟨34, true, (179689/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 70, [95, 14, 88], ⟨356, true, (354407/1000000)⟩⟩, ⟨.polynomial 91, [96, 51, 24], ⟨359, true, (384727/1000000)⟩⟩, ⟨.polynomial 71, [95, 93, 26], ⟨145, true, (3813/12500)⟩⟩, ⟨.polynomial 72, [96, 40, 91], ⟨456, true, (306169/1000000)⟩⟩, ⟨.polynomial 98, [97, 94, 27], ⟨459, true, (292337/1000000)⟩⟩, ⟨.polynomial 74, [93, 92, 17], ⟨568, true, (90673/250000)⟩⟩, ⟨.polynomial 92, [93, 29, 60], ⟨589, true, (321809/1000000)⟩⟩, ⟨.polynomial 2, [16, 114, 69, 65, 87], ⟨15, true, (25767/200000)⟩⟩]
def state67 : List Endpoint := [⟨15, true, (25767/200000)⟩, ⟨589, true, (321809/1000000)⟩, ⟨568, true, (90673/250000)⟩, ⟨459, true, (292337/1000000)⟩, ⟨456, true, (306169/1000000)⟩, ⟨145, true, (3813/12500)⟩, ⟨359, true, (384727/1000000)⟩, ⟨356, true, (354407/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 3, [17, 114, 117, 14, 89], ⟨56, true, (192087/1000000)⟩⟩, ⟨.polynomial 4, [18, 105, 57, 65, 92], ⟨358, true, (136809/1000000)⟩⟩, ⟨.polynomial 75, [58, 8, 20, 0, 92], ⟨389, true, (197039/1000000)⟩⟩, ⟨.polynomial 106, [114, 101, 56, 42, 36], ⟨489, true, (94731/1000000)⟩⟩, ⟨.polynomial 5, [109, 104, 108, 9, 50], ⟨148, true, (2016/15625)⟩⟩, ⟨.polynomial 99, [21, 108, 22, 114, 60], ⟨57, true, (2332/15625)⟩⟩, ⟨.polynomial 8, [23, 103, 6, 12, 53], ⟨59, true, (134623/1000000)⟩⟩, ⟨.polynomial 10, [20, 110, 116, 15, 62], ⟨157, true, (59707/500000)⟩⟩]
def state68 : List Endpoint := [⟨157, true, (59707/500000)⟩, ⟨59, true, (134623/1000000)⟩, ⟨57, true, (2332/15625)⟩, ⟨148, true, (2016/15625)⟩, ⟨489, true, (94731/1000000)⟩, ⟨389, true, (197039/1000000)⟩, ⟨358, true, (136809/1000000)⟩, ⟨56, true, (192087/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 94, [117, 14, 19, 111, 63], ⟨579, true, (106547/1000000)⟩⟩, ⟨.polynomial 12, [79, 106, 124, 17, 95], ⟨139, true, (109071/1000000)⟩⟩, ⟨.polynomial 107, [127, 12, 124, 17, 67], ⟨368, true, (156067/1000000)⟩⟩, ⟨.polynomial 14, [67, 111, 25, 115, 92], ⟨48, true, (140719/1000000)⟩⟩, ⟨.polynomial 78, [122, 68, 14, 132, 24, 129, 102], ⟨268, true, (117493/1000000)⟩⟩, ⟨.polynomial 100, [113, 39, 11, 73, 117, 7, 41], ⟨345, true, (69271/500000)⟩⟩, ⟨.polynomial 80, [116, 25, 54, 68, 4, 124, 96], ⟨369, true, (25693/250000)⟩⟩, ⟨.polynomial 81, [54, 26, 11, 124, 113, 27, 98], ⟨789, true, (122861/1000000)⟩⟩]
def state69 : List Endpoint := [⟨789, true, (122861/1000000)⟩, ⟨369, true, (25693/250000)⟩, ⟨345, true, (69271/500000)⟩, ⟨268, true, (117493/1000000)⟩, ⟨48, true, (140719/1000000)⟩, ⟨368, true, (156067/1000000)⟩, ⟨139, true, (109071/1000000)⟩, ⟨579, true, (106547/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨789, true, (122861/1000000)⟩, ⟨369, true, (25693/250000)⟩, ⟨345, true, (69271/500000)⟩, ⟨268, true, (117493/1000000)⟩, ⟨48, true, (140719/1000000)⟩, ⟨368, true, (156067/1000000)⟩, ⟨139, true, (109071/1000000)⟩, ⟨579, true, (106547/1000000)⟩, ⟨157, true, (59707/500000)⟩, ⟨59, true, (134623/1000000)⟩, ⟨57, true, (2332/15625)⟩, ⟨148, true, (2016/15625)⟩, ⟨389, true, (197039/1000000)⟩, ⟨358, true, (136809/1000000)⟩, ⟨56, true, (192087/1000000)⟩, ⟨15, true, (25767/200000)⟩, ⟨589, true, (321809/1000000)⟩, ⟨568, true, (90673/250000)⟩, ⟨459, true, (292337/1000000)⟩, ⟨456, true, (306169/1000000)⟩, ⟨359, true, (384727/1000000)⟩, ⟨356, true, (354407/1000000)⟩, ⟨279, true, (357891/1000000)⟩, ⟨127, true, (376081/1000000)⟩, ⟨259, true, (9879/25000)⟩, ⟨258, true, (400319/1000000)⟩, ⟨125, true, (408161/1000000)⟩, ⟨34, true, (179689/500000)⟩, ⟨35, true, (14293/20000)⟩, ⟨39, true, (298911/1000000)⟩, ⟨178, true, (155133/1000000)⟩, ⟨367, true, (168407/1000000)⟩, ⟨137, true, (50773/200000)⟩, ⟨78, true, (5483/25000)⟩, ⟨37, true, (197427/500000)⟩, ⟨137, false, (563579/1000000)⟩, ⟨17, true, (152551/1000000)⟩, ⟨27, false, (133871/250000)⟩, ⟨356, false, (113281/200000)⟩, ⟨478, true, (98023/1000000)⟩, ⟨569, true, (5229/25000)⟩, ⟨135, false, (430939/500000)⟩, ⟨234, true, (26251/200000)⟩, ⟨79, true, (170053/1000000)⟩, ⟨289, true, (9961/25000)⟩, ⟨235, true, (201613/500000)⟩, ⟨38, true, (341433/1000000)⟩, ⟨47, true, (75281/500000)⟩, ⟨347, true, (140097/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (343270194517/500000000000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31, 33, 34, 37, 38, 39, 41, 42, 43, 45, 51, 53, 55, 60, 63, 64, 65, 68, 70, 72, 76, 77, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 101, [83, 85, 77, 91, 48, 86, 35], ⟨246, true, (27681/250000)⟩⟩, ⟨.polynomial 102, [20, 7, 41, 84, 19, 81, 42], ⟨469, true, (44139/250000)⟩⟩, ⟨.polynomial 20, [47, 79, 83, 92, 89, 85, 59], ⟨237, true, (217227/1000000)⟩⟩, ⟨.polynomial 25, [31, 42, 16, 50, 49, 82, 66], ⟨347, true, (70233/500000)⟩⟩, ⟨.polynomial 26, [32, 80, 13, 0, 33, 83, 62], ⟨47, true, (7539/50000)⟩⟩, ⟨.polynomial 103, [30, 81, 49, 84, 29, 44, 59], ⟨247, true, (164621/1000000)⟩⟩, ⟨.polynomial 31, [26, 98, 15, 11, 35, 23, 74], ⟨689, true, (94487/500000)⟩⟩, ⟨.polynomial 95, [34, 14, 9, 50, 35, 83, 72], ⟨379, true, (4649/25000)⟩⟩]
def state70 : List Endpoint := [⟨379, true, (4649/25000)⟩, ⟨689, true, (94487/500000)⟩, ⟨247, true, (164621/1000000)⟩, ⟨47, true, (7539/50000)⟩, ⟨347, true, (70233/500000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨469, true, (44139/250000)⟩, ⟨246, true, (27681/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 35, [36, 80, 23, 20, 57, 24, 49], ⟨89, true, (110281/500000)⟩⟩, ⟨.polynomial 82, [105, 23, 97], ⟨25, true, (378087/1000000)⟩⟩, ⟨.polynomial 104, [78, 105, 31], ⟨56, false, (106699/250000)⟩⟩, ⟨.polynomial 39, [106, 103, 16], ⟨38, true, (342067/1000000)⟩⟩, ⟨.polynomial 40, [22, 45, 85], ⟨58, true, (7212/15625)⟩⟩, ⟨.polynomial 83, [64, 101, 51], ⟨235, false, (340301/500000)⟩⟩, ⟨.polynomial 41, [11, 101, 95], ⟨235, true, (403227/1000000)⟩⟩, ⟨.polynomial 105, [14, 99, 13], ⟨249, true, (9507/25000)⟩⟩]
def state71 : List Endpoint := [⟨249, true, (9507/25000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨235, false, (340301/500000)⟩, ⟨58, true, (7212/15625)⟩, ⟨38, true, (342067/1000000)⟩, ⟨56, false, (106699/250000)⟩, ⟨25, true, (378087/1000000)⟩, ⟨89, true, (110281/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 46, [19, 100, 9], ⟨289, true, (399467/1000000)⟩⟩, ⟨.polynomial 96, [98, 49, 25], ⟨135, true, (466279/1000000)⟩⟩, ⟨.polynomial 48, [99, 10, 25], ⟨359, true, (385507/1000000)⟩⟩, ⟨.polynomial 49, [27, 92, 49], ⟨158, true, (367547/1000000)⟩⟩, ⟨.polynomial 85, [93, 27, 20], ⟨589, true, (40301/125000)⟩⟩, ⟨.polynomial 86, [43, 58], ⟨79, true, (85277/500000)⟩⟩, ⟨.polynomial 88, [24], ⟨135, false, (430729/500000)⟩⟩, ⟨.polynomial 88, [5], ⟨345, false, (533721/1000000)⟩⟩]
def state72 : List Endpoint := [⟨345, false, (533721/1000000)⟩, ⟨135, false, (430729/500000)⟩, ⟨79, true, (85277/500000)⟩, ⟨589, true, (40301/125000)⟩, ⟨158, true, (367547/1000000)⟩, ⟨359, true, (385507/1000000)⟩, ⟨135, true, (466279/1000000)⟩, ⟨289, true, (399467/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [94, 27, 116, 120, 19, 18, 63], ⟨467, true, (120393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [95, 28, 117, 121, 34, 49, 4], ⟨569, true, (209889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [96, 29, 118, 122, 62, 49, 56], ⟨167, true, (190511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 30, 119, 123, 5, 49, 27], ⟨679, true, (86217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [96, 49, 42, 123, 32, 110, 106], ⟨468, true, (22469/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [97, 50, 43, 124, 122, 35, 104], ⟨169, true, (96531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [98, 111, 40, 64, 34, 112, 108], ⟨478, true, (24519/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [98, 36, 123, 126, 59, 18], ⟨56, true, (48023/250000)⟩⟩]
def state73 : List Endpoint := [⟨56, true, (48023/250000)⟩, ⟨478, true, (24519/250000)⟩, ⟨169, true, (96531/1000000)⟩, ⟨468, true, (22469/200000)⟩, ⟨679, true, (86217/500000)⟩, ⟨167, true, (190511/1000000)⟩, ⟨569, true, (209889/1000000)⟩, ⟨467, true, (120393/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨56, true, (48023/250000)⟩, ⟨478, true, (24519/250000)⟩, ⟨169, true, (96531/1000000)⟩, ⟨468, true, (22469/200000)⟩, ⟨679, true, (86217/500000)⟩, ⟨167, true, (190511/1000000)⟩, ⟨569, true, (209889/1000000)⟩, ⟨467, true, (120393/1000000)⟩, ⟨345, false, (533721/1000000)⟩, ⟨135, false, (430729/500000)⟩, ⟨79, true, (85277/500000)⟩, ⟨158, true, (367547/1000000)⟩, ⟨359, true, (385507/1000000)⟩, ⟨135, true, (466279/1000000)⟩, ⟨289, true, (399467/1000000)⟩, ⟨249, true, (9507/25000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨235, false, (340301/500000)⟩, ⟨58, true, (7212/15625)⟩, ⟨38, true, (342067/1000000)⟩, ⟨56, false, (106699/250000)⟩, ⟨25, true, (378087/1000000)⟩, ⟨89, true, (110281/500000)⟩, ⟨379, true, (4649/25000)⟩, ⟨689, true, (94487/500000)⟩, ⟨47, true, (7539/50000)⟩, ⟨347, true, (70233/500000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨789, true, (122861/1000000)⟩, ⟨369, true, (25693/250000)⟩, ⟨345, true, (69271/500000)⟩, ⟨48, true, (140719/1000000)⟩, ⟨368, true, (156067/1000000)⟩, ⟨139, true, (109071/1000000)⟩, ⟨59, true, (134623/1000000)⟩, ⟨148, true, (2016/15625)⟩, ⟨358, true, (136809/1000000)⟩, ⟨15, true, (25767/200000)⟩, ⟨568, true, (90673/250000)⟩, ⟨356, true, (354407/1000000)⟩, ⟨259, true, (9879/25000)⟩, ⟨258, true, (400319/1000000)⟩, ⟨125, true, (408161/1000000)⟩, ⟨34, true, (179689/500000)⟩, ⟨35, true, (14293/20000)⟩, ⟨39, true, (298911/1000000)⟩, ⟨367, true, (168407/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 36, 37, 38, 41, 43, 45, 47, 49, 53, 56, 57, 58, 59, 60, 61, 63, 74, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [64, 32, 88, 91, 65, 36], ⟨356, false, (283161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [65, 33, 89, 92, 38, 14, 12], ⟨156, true, (222929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 80, 86, 29, 54, 70], ⟨27, false, (16733/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 81, 87, 30, 24, 47], ⟨57, true, (29863/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [21, 82, 88, 31, 51, 62], ⟨247, false, (483497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [22, 83, 89, 32, 64, 62], ⟨127, false, (348239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [23, 84, 90, 33, 48, 19], ⟨157, true, (59743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [24, 85, 91, 34, 47, 19], ⟨579, true, (106673/1000000)⟩⟩]
def state74 : List Endpoint := [⟨579, true, (106673/1000000)⟩, ⟨157, true, (59743/500000)⟩, ⟨127, false, (348239/500000)⟩, ⟨247, false, (483497/1000000)⟩, ⟨57, true, (29863/200000)⟩, ⟨27, false, (16733/31250)⟩, ⟨156, true, (222929/1000000)⟩, ⟨356, false, (283161/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 13, 90, 91, 55, 88, 34], ⟨346, true, (173429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 80, 55, 87, 57, 46, 58], ⟨17, true, (152683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 81, 56, 88, 29, 70, 98], ⟨78, false, (513761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 82, 57, 89, 20, 88], ⟨137, false, (563253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [66, 4, 85, 88, 55, 56, 57], ⟨37, true, (197527/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [67, 5, 86, 89, 44, 31, 35], ⟨78, true, (220133/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [68, 6, 87, 90, 100, 55, 28], ⟨278, true, (214649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [69, 7, 88, 91, 95, 28, 48], ⟨137, true, (254619/1000000)⟩⟩]
def state75 : List Endpoint := [⟨137, true, (254619/1000000)⟩, ⟨278, true, (214649/1000000)⟩, ⟨78, true, (220133/1000000)⟩, ⟨37, true, (197527/500000)⟩, ⟨137, false, (563253/1000000)⟩, ⟨78, false, (513761/1000000)⟩, ⟨17, true, (152683/1000000)⟩, ⟨346, true, (173429/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [70, 8, 89, 92, 7, 55, 45], ⟨367, true, (168707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [71, 9, 90, 93, 52, 28, 86], ⟨178, true, (155603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [72, 10, 91, 94, 21, 56, 42], ⟨678, true, (177149/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 1, 89, 12, 19, 68, 107], ⟨67, true, (22983/200000)⟩⟩, ⟨.polynomial 59, [64, 75], ⟨39, true, (298999/1000000)⟩⟩, ⟨.polynomial 60, [1, 92], ⟨35, true, (142953/200000)⟩⟩, ⟨.polynomial 97, [114, 22, 107], ⟨25, true, (94523/250000)⟩⟩, ⟨.polynomial 61, [114, 113, 14], ⟨34, true, (359429/1000000)⟩⟩]
def state76 : List Endpoint := [⟨34, true, (359429/1000000)⟩, ⟨25, true, (94523/250000)⟩, ⟨35, true, (142953/200000)⟩, ⟨39, true, (298999/1000000)⟩, ⟨67, true, (22983/200000)⟩, ⟨678, true, (177149/1000000)⟩, ⟨178, true, (155603/1000000)⟩, ⟨367, true, (168707/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 64, [20, 10, 94], ⟨58, true, (28903/62500)⟩⟩, ⟨.polynomial 1, [110, 108, 23], ⟨125, true, (408929/1000000)⟩⟩, ⟨.polynomial 66, [110, 11, 96], ⟨258, true, (400649/1000000)⟩⟩, ⟨.polynomial 67, [112, 108, 33], ⟨259, true, (395889/1000000)⟩⟩, ⟨.polynomial 68, [111, 110, 33], ⟨127, true, (376511/1000000)⟩⟩, ⟨.polynomial 69, [111, 110, 33], ⟨279, true, (179217/500000)⟩⟩, ⟨.polynomial 90, [108, 14, 23], ⟨135, true, (93421/200000)⟩⟩, ⟨.polynomial 70, [109, 14, 102], ⟨356, true, (354707/1000000)⟩⟩]
def state77 : List Endpoint := [⟨356, true, (354707/1000000)⟩, ⟨135, true, (93421/200000)⟩, ⟨279, true, (179217/500000)⟩, ⟨127, true, (376511/1000000)⟩, ⟨259, true, (395889/1000000)⟩, ⟨258, true, (400649/1000000)⟩, ⟨125, true, (408929/1000000)⟩, ⟨58, true, (28903/62500)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨356, true, (354707/1000000)⟩, ⟨135, true, (93421/200000)⟩, ⟨279, true, (179217/500000)⟩, ⟨127, true, (376511/1000000)⟩, ⟨259, true, (395889/1000000)⟩, ⟨258, true, (400649/1000000)⟩, ⟨125, true, (408929/1000000)⟩, ⟨58, true, (28903/62500)⟩, ⟨34, true, (359429/1000000)⟩, ⟨25, true, (94523/250000)⟩, ⟨35, true, (142953/200000)⟩, ⟨39, true, (298999/1000000)⟩, ⟨678, true, (177149/1000000)⟩, ⟨178, true, (155603/1000000)⟩, ⟨367, true, (168707/1000000)⟩, ⟨137, true, (254619/1000000)⟩, ⟨78, true, (220133/1000000)⟩, ⟨37, true, (197527/500000)⟩, ⟨137, false, (563253/1000000)⟩, ⟨78, false, (513761/1000000)⟩, ⟨17, true, (152683/1000000)⟩, ⟨579, true, (106673/1000000)⟩, ⟨157, true, (59743/500000)⟩, ⟨247, false, (483497/1000000)⟩, ⟨27, false, (16733/31250)⟩, ⟨356, false, (283161/500000)⟩, ⟨478, true, (24519/250000)⟩, ⟨169, true, (96531/1000000)⟩, ⟨569, true, (209889/1000000)⟩, ⟨467, true, (120393/1000000)⟩, ⟨345, false, (533721/1000000)⟩, ⟨135, false, (430729/500000)⟩, ⟨79, true, (85277/500000)⟩, ⟨249, true, (9507/25000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨235, false, (340301/500000)⟩, ⟨38, true, (342067/1000000)⟩, ⟨56, false, (106699/250000)⟩, ⟨379, true, (4649/25000)⟩, ⟨47, true, (7539/50000)⟩, ⟨347, true, (70233/500000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨789, true, (122861/1000000)⟩, ⟨345, true, (69271/500000)⟩, ⟨59, true, (134623/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 33, 34, 38, 39, 40, 41, 42, 47, 48, 49, 51, 52, 55, 57, 58, 59, 60, 62, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [76, 38, 21], ⟨359, true, (385633/1000000)⟩⟩, ⟨.polynomial 71, [75, 73, 23], ⟨145, true, (152743/500000)⟩⟩, ⟨.polynomial 72, [76, 31, 71], ⟨456, true, (306393/1000000)⟩⟩, ⟨.polynomial 98, [77, 74, 24], ⟨459, true, (292673/1000000)⟩⟩, ⟨.polynomial 74, [73, 72, 16], ⟨568, true, (363149/1000000)⟩⟩, ⟨.polynomial 92, [73, 26, 47], ⟨589, true, (161267/500000)⟩⟩, ⟨.polynomial 2, [16, 93, 52, 50, 67], ⟨15, true, (129053/1000000)⟩⟩, ⟨.polynomial 3, [17, 93, 96, 14, 69], ⟨56, true, (96127/500000)⟩⟩]
def state78 : List Endpoint := [⟨56, true, (96127/500000)⟩, ⟨15, true, (129053/1000000)⟩, ⟨589, true, (161267/500000)⟩, ⟨568, true, (363149/1000000)⟩, ⟨459, true, (292673/1000000)⟩, ⟨456, true, (306393/1000000)⟩, ⟨145, true, (152743/500000)⟩, ⟨359, true, (385633/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 4, [18, 85, 44, 51, 72], ⟨358, true, (1371/10000)⟩⟩, ⟨.polynomial 75, [45, 8, 20, 0, 72], ⟨389, true, (39557/200000)⟩⟩, ⟨.polynomial 106, [94, 81, 43, 36, 33], ⟨489, true, (95027/1000000)⟩⟩, ⟨.polynomial 5, [89, 84, 88, 9, 41], ⟨148, true, (129531/1000000)⟩⟩, ⟨.polynomial 99, [21, 88, 22, 94, 47], ⟨57, true, (37333/250000)⟩⟩, ⟨.polynomial 8, [23, 83, 6, 12, 44], ⟨59, true, (67467/500000)⟩⟩, ⟨.polynomial 10, [20, 90, 96, 15, 49], ⟨157, true, (14963/125000)⟩⟩, ⟨.polynomial 94, [97, 14, 19, 91, 50], ⟨579, true, (10679/100000)⟩⟩]
def state79 : List Endpoint := [⟨579, true, (10679/100000)⟩, ⟨157, true, (14963/125000)⟩, ⟨59, true, (67467/500000)⟩, ⟨57, true, (37333/250000)⟩, ⟨148, true, (129531/1000000)⟩, ⟨489, true, (95027/1000000)⟩, ⟨389, true, (39557/200000)⟩, ⟨358, true, (1371/10000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 12, [62, 86, 103, 17, 75], ⟨139, true, (2731/25000)⟩⟩, ⟨.polynomial 107, [106, 12, 103, 17, 54], ⟨368, true, (78211/500000)⟩⟩, ⟨.polynomial 14, [54, 91, 25, 95, 72], ⟨48, true, (14099/100000)⟩⟩, ⟨.polynomial 78, [102, 55, 14, 111, 24, 108, 82], ⟨268, true, (29411/250000)⟩⟩, ⟨.polynomial 100, [93, 37, 11, 59, 97, 7, 39], ⟨345, true, (6939/50000)⟩⟩, ⟨.polynomial 80, [96, 25, 48, 55, 4, 104, 76], ⟨369, true, (51453/500000)⟩⟩, ⟨.polynomial 81, [48, 26, 11, 104, 93, 27, 78], ⟨789, true, (123079/1000000)⟩⟩, ⟨.polynomial 101, [101, 103, 95, 108, 63, 104, 41], ⟨246, true, (110849/1000000)⟩⟩]
def state80 : List Endpoint := [⟨246, true, (110849/1000000)⟩, ⟨789, true, (123079/1000000)⟩, ⟨369, true, (51453/500000)⟩, ⟨345, true, (6939/50000)⟩, ⟨268, true, (29411/250000)⟩, ⟨48, true, (14099/100000)⟩, ⟨368, true, (78211/500000)⟩, ⟨139, true, (2731/25000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 102, [21, 7, 52, 102, 20, 99, 55], ⟨469, true, (88569/500000)⟩⟩, ⟨.polynomial 25, [35, 51, 16, 64, 61, 99, 83], ⟨347, true, (5627/40000)⟩⟩, ⟨.polynomial 26, [36, 97, 12, 0, 37, 100, 79], ⟨47, true, (1509/10000)⟩⟩, ⟨.polynomial 31, [26, 113, 13, 9, 38, 22, 90], ⟨689, true, (94687/500000)⟩⟩, ⟨.polynomial 95, [36, 12, 7, 60, 38, 99, 88], ⟨379, true, (186269/1000000)⟩⟩, ⟨.polynomial 35, [39, 96, 22, 19, 75, 23, 60], ⟨89, true, (2211/10000)⟩⟩, ⟨.polynomial 82, [120, 22, 113], ⟨25, true, (189127/500000)⟩⟩, ⟨.polynomial 104, [94, 120, 31], ⟨56, false, (6664/15625)⟩⟩]
def state81 : List Endpoint := [⟨56, false, (6664/15625)⟩, ⟨25, true, (189127/500000)⟩, ⟨89, true, (2211/10000)⟩, ⟨379, true, (186269/1000000)⟩, ⟨689, true, (94687/500000)⟩, ⟨47, true, (1509/10000)⟩, ⟨347, true, (5627/40000)⟩, ⟨469, true, (88569/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨56, false, (6664/15625)⟩, ⟨25, true, (189127/500000)⟩, ⟨89, true, (2211/10000)⟩, ⟨379, true, (186269/1000000)⟩, ⟨689, true, (94687/500000)⟩, ⟨47, true, (1509/10000)⟩, ⟨347, true, (5627/40000)⟩, ⟨469, true, (88569/500000)⟩, ⟨246, true, (110849/1000000)⟩, ⟨789, true, (123079/1000000)⟩, ⟨369, true, (51453/500000)⟩, ⟨345, true, (6939/50000)⟩, ⟨268, true, (29411/250000)⟩, ⟨48, true, (14099/100000)⟩, ⟨368, true, (78211/500000)⟩, ⟨139, true, (2731/25000)⟩, ⟨579, true, (10679/100000)⟩, ⟨157, true, (14963/125000)⟩, ⟨59, true, (67467/500000)⟩, ⟨57, true, (37333/250000)⟩, ⟨148, true, (129531/1000000)⟩, ⟨358, true, (1371/10000)⟩, ⟨56, true, (96127/500000)⟩, ⟨15, true, (129053/1000000)⟩, ⟨568, true, (363149/1000000)⟩, ⟨356, true, (354707/1000000)⟩, ⟨279, true, (179217/500000)⟩, ⟨127, true, (376511/1000000)⟩, ⟨259, true, (395889/1000000)⟩, ⟨258, true, (400649/1000000)⟩, ⟨125, true, (408929/1000000)⟩, ⟨34, true, (359429/1000000)⟩, ⟨35, true, (142953/200000)⟩, ⟨39, true, (298999/1000000)⟩, ⟨178, true, (155603/1000000)⟩, ⟨367, true, (168707/1000000)⟩, ⟨137, true, (254619/1000000)⟩, ⟨78, true, (220133/1000000)⟩, ⟨37, true, (197527/500000)⟩, ⟨17, true, (152683/1000000)⟩, ⟨27, false, (16733/31250)⟩, ⟨356, false, (283161/500000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 32, 34, 35, 36, 37, 38, 40, 42, 43, 45, 46, 47, 48, 49, 52, 56, 57, 66, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 39, [88, 85, 14], ⟨38, true, (171211/500000)⟩⟩, ⟨.polynomial 40, [20, 38, 68], ⟨58, true, (92493/200000)⟩⟩, ⟨.polynomial 83, [49, 84, 43], ⟨235, false, (680519/1000000)⟩⟩, ⟨.polynomial 105, [11, 81, 10], ⟨249, true, (380987/1000000)⟩⟩, ⟨.polynomial 46, [16, 82, 8], ⟨289, true, (200009/500000)⟩⟩, ⟨.polynomial 96, [80, 41, 22], ⟨135, true, (467323/1000000)⟩⟩, ⟨.polynomial 48, [81, 9, 22], ⟨359, true, (386059/1000000)⟩⟩, ⟨.polynomial 49, [24, 74, 41], ⟨158, true, (368307/1000000)⟩⟩]
def state82 : List Endpoint := [⟨158, true, (368307/1000000)⟩, ⟨359, true, (386059/1000000)⟩, ⟨135, true, (467323/1000000)⟩, ⟨289, true, (200009/500000)⟩, ⟨249, true, (380987/1000000)⟩, ⟨235, false, (680519/1000000)⟩, ⟨58, true, (92493/200000)⟩, ⟨38, true, (171211/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 85, [75, 24, 17], ⟨589, true, (322869/1000000)⟩⟩, ⟨.polynomial 86, [35, 49], ⟨79, true, (170823/1000000)⟩⟩, ⟨.polynomial 88, [21], ⟨135, false, (43061/50000)⟩⟩, ⟨.polynomial 88, [5], ⟨345, false, (532677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [76, 24, 97, 101, 30, 40, 3], ⟨569, true, (42059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 25, 98, 102, 52, 40, 47], ⟨167, true, (763/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [78, 26, 99, 103, 4, 40, 23], ⟨679, true, (17273/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 40, 37, 103, 28, 91, 87], ⟨468, true, (112471/1000000)⟩⟩]
def state83 : List Endpoint := [⟨468, true, (112471/1000000)⟩, ⟨679, true, (17273/100000)⟩, ⟨167, true, (763/4000)⟩, ⟨569, true, (42059/200000)⟩, ⟨345, false, (532677/1000000)⟩, ⟨135, false, (43061/50000)⟩, ⟨79, true, (170823/1000000)⟩, ⟨589, true, (322869/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 41, 38, 104, 102, 31, 85], ⟨169, true, (96571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 92, 36, 55, 30, 93, 89], ⟨478, true, (19621/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 32, 103, 106, 50, 16], ⟨56, true, (192257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 33, 104, 107, 81, 40], ⟨356, false, (22651/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 34, 105, 108, 43, 14, 12], ⟨156, true, (22337/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 96, 102, 64, 70, 86], ⟨27, false, (267719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [19, 97, 103, 65, 23, 54], ⟨57, true, (37343/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [20, 98, 104, 66, 67, 78], ⟨247, false, (30217/62500)⟩⟩]
def state84 : List Endpoint := [⟨247, false, (30217/62500)⟩, ⟨57, true, (37343/250000)⟩, ⟨27, false, (267719/500000)⟩, ⟨156, true, (22337/100000)⟩, ⟨356, false, (22651/40000)⟩, ⟨56, true, (192257/1000000)⟩, ⟨478, true, (19621/200000)⟩, ⟨169, true, (96571/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [21, 99, 105, 67, 80, 78], ⟨127, false, (696461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [22, 100, 106, 68, 55, 19], ⟨157, true, (29937/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [23, 101, 107, 69, 54, 19], ⟨579, true, (106861/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 13, 106, 107, 71, 104, 33], ⟨346, true, (86729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 96, 63, 103, 73, 51, 74], ⟨17, true, (38189/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 97, 64, 104, 28, 86, 114], ⟨78, false, (513673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [81, 3, 100, 103, 61, 62, 63], ⟨37, true, (395163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [82, 4, 101, 104, 44, 29, 33], ⟨78, true, (220581/1000000)⟩⟩]
def state85 : List Endpoint := [⟨78, true, (220581/1000000)⟩, ⟨37, true, (395163/1000000)⟩, ⟨78, false, (513673/1000000)⟩, ⟨17, true, (38189/250000)⟩, ⟨346, true, (86729/500000)⟩, ⟨579, true, (106861/1000000)⟩, ⟨157, true, (29937/250000)⟩, ⟨127, false, (696461/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨78, true, (220581/1000000)⟩, ⟨37, true, (395163/1000000)⟩, ⟨78, false, (513673/1000000)⟩, ⟨17, true, (38189/250000)⟩, ⟨346, true, (86729/500000)⟩, ⟨579, true, (106861/1000000)⟩, ⟨157, true, (29937/250000)⟩, ⟨247, false, (30217/62500)⟩, ⟨57, true, (37343/250000)⟩, ⟨27, false, (267719/500000)⟩, ⟨156, true, (22337/100000)⟩, ⟨356, false, (22651/40000)⟩, ⟨56, true, (192257/1000000)⟩, ⟨478, true, (19621/200000)⟩, ⟨169, true, (96571/1000000)⟩, ⟨468, true, (112471/1000000)⟩, ⟨679, true, (17273/100000)⟩, ⟨167, true, (763/4000)⟩, ⟨569, true, (42059/200000)⟩, ⟨345, false, (532677/1000000)⟩, ⟨135, false, (43061/50000)⟩, ⟨79, true, (170823/1000000)⟩, ⟨158, true, (368307/1000000)⟩, ⟨135, true, (467323/1000000)⟩, ⟨289, true, (200009/500000)⟩, ⟨249, true, (380987/1000000)⟩, ⟨235, false, (680519/1000000)⟩, ⟨38, true, (171211/500000)⟩, ⟨56, false, (6664/15625)⟩, ⟨379, true, (186269/1000000)⟩, ⟨689, true, (94687/500000)⟩, ⟨47, true, (1509/10000)⟩, ⟨789, true, (123079/1000000)⟩, ⟨369, true, (51453/500000)⟩, ⟨345, true, (6939/50000)⟩, ⟨139, true, (2731/25000)⟩, ⟨59, true, (67467/500000)⟩, ⟨148, true, (129531/1000000)⟩, ⟨568, true, (363149/1000000)⟩, ⟨356, true, (354707/1000000)⟩, ⟨258, true, (400649/1000000)⟩, ⟨35, true, (142953/200000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 32, 35, 36, 37, 41, 42, 43, 47, 50, 52, 56, 57, 61, 64, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [50, 5, 68, 71, 81, 40, 24], ⟨278, true, (214823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [51, 6, 69, 72, 76, 24, 36], ⟨137, true, (127527/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [52, 7, 70, 73, 6, 41, 35], ⟨367, true, (84439/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [53, 8, 71, 74, 40, 25, 67], ⟨178, true, (155883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [54, 9, 72, 75, 19, 42, 34], ⟨678, true, (35479/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 1, 70, 11, 17, 51, 88], ⟨67, true, (5749/50000)⟩⟩, ⟨.polynomial 59, [47, 57], ⟨39, true, (299047/1000000)⟩⟩, ⟨.polynomial 60, [1, 73], ⟨35, true, (71483/100000)⟩⟩]
def state86 : List Endpoint := [⟨35, true, (71483/100000)⟩, ⟨39, true, (299047/1000000)⟩, ⟨67, true, (5749/50000)⟩, ⟨678, true, (35479/200000)⟩, ⟨178, true, (155883/1000000)⟩, ⟨367, true, (84439/500000)⟩, ⟨137, true, (127527/500000)⟩, ⟨278, true, (214823/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 97, [95, 20, 88], ⟨25, true, (378257/1000000)⟩⟩, ⟨.polynomial 61, [95, 94, 13], ⟨34, true, (179729/500000)⟩⟩, ⟨.polynomial 64, [18, 10, 75], ⟨58, true, (462953/1000000)⟩⟩, ⟨.polynomial 1, [91, 89, 21], ⟨125, true, (40937/100000)⟩⟩, ⟨.polynomial 66, [91, 11, 77], ⟨258, true, (400823/1000000)⟩⟩, ⟨.polynomial 67, [93, 89, 31], ⟨259, true, (79259/200000)⟩⟩, ⟨.polynomial 68, [92, 91, 31], ⟨127, true, (1507/4000)⟩⟩, ⟨.polynomial 69, [92, 91, 31], ⟨279, true, (35873/100000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (35873/100000)⟩, ⟨127, true, (1507/4000)⟩, ⟨259, true, (79259/200000)⟩, ⟨258, true, (400823/1000000)⟩, ⟨125, true, (40937/100000)⟩, ⟨58, true, (462953/1000000)⟩, ⟨34, true, (179729/500000)⟩, ⟨25, true, (378257/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 90, [89, 14, 22], ⟨135, true, (233901/500000)⟩⟩, ⟨.polynomial 70, [90, 14, 83], ⟨356, true, (177439/500000)⟩⟩, ⟨.polynomial 91, [91, 47, 23], ⟨359, true, (38613/100000)⟩⟩, ⟨.polynomial 71, [90, 88, 25], ⟨145, true, (76437/250000)⟩⟩, ⟨.polynomial 74, [86, 85, 15], ⟨568, true, (72679/200000)⟩⟩, ⟨.polynomial 92, [86, 26, 53], ⟨589, true, (16147/50000)⟩⟩, ⟨.polynomial 2, [14, 106, 67, 58, 81], ⟨15, true, (64587/500000)⟩⟩, ⟨.polynomial 3, [15, 106, 109, 12, 83], ⟨56, true, (192347/1000000)⟩⟩]
def state88 : List Endpoint := [⟨56, true, (192347/1000000)⟩, ⟨15, true, (64587/500000)⟩, ⟨589, true, (16147/50000)⟩, ⟨568, true, (72679/200000)⟩, ⟨145, true, (76437/250000)⟩, ⟨359, true, (38613/100000)⟩, ⟨356, true, (177439/500000)⟩, ⟨135, true, (233901/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 4, [16, 98, 51, 58, 86], ⟨358, true, (27453/200000)⟩⟩, ⟨.polynomial 75, [52, 6, 18, 0, 86], ⟨389, true, (198201/1000000)⟩⟩, ⟨.polynomial 106, [107, 94, 51, 39, 33], ⟨489, true, (47599/500000)⟩⟩, ⟨.polynomial 5, [102, 97, 101, 7, 46], ⟨148, true, (129831/1000000)⟩⟩, ⟨.polynomial 99, [19, 101, 20, 107, 54], ⟨57, true, (149381/1000000)⟩⟩, ⟨.polynomial 8, [21, 96, 6, 10, 49], ⟨59, true, (135107/1000000)⟩⟩, ⟨.polynomial 10, [18, 103, 109, 13, 56], ⟨157, true, (59937/500000)⟩⟩, ⟨.polynomial 94, [110, 12, 17, 104, 57], ⟨579, true, (53463/500000)⟩⟩]
def state89 : List Endpoint := [⟨579, true, (53463/500000)⟩, ⟨157, true, (59937/500000)⟩, ⟨59, true, (135107/1000000)⟩, ⟨57, true, (149381/1000000)⟩, ⟨148, true, (129831/1000000)⟩, ⟨489, true, (47599/500000)⟩, ⟨389, true, (198201/1000000)⟩, ⟨358, true, (27453/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨579, true, (53463/500000)⟩, ⟨157, true, (59937/500000)⟩, ⟨59, true, (135107/1000000)⟩, ⟨57, true, (149381/1000000)⟩, ⟨148, true, (129831/1000000)⟩, ⟨489, true, (47599/500000)⟩, ⟨389, true, (198201/1000000)⟩, ⟨358, true, (27453/200000)⟩, ⟨56, true, (192347/1000000)⟩, ⟨15, true, (64587/500000)⟩, ⟨589, true, (16147/50000)⟩, ⟨568, true, (72679/200000)⟩, ⟨359, true, (38613/100000)⟩, ⟨356, true, (177439/500000)⟩, ⟨135, true, (233901/500000)⟩, ⟨279, true, (35873/100000)⟩, ⟨127, true, (1507/4000)⟩, ⟨259, true, (79259/200000)⟩, ⟨258, true, (400823/1000000)⟩, ⟨125, true, (40937/100000)⟩, ⟨58, true, (462953/1000000)⟩, ⟨34, true, (179729/500000)⟩, ⟨35, true, (71483/100000)⟩, ⟨39, true, (299047/1000000)⟩, ⟨178, true, (155883/1000000)⟩, ⟨367, true, (84439/500000)⟩, ⟨137, true, (127527/500000)⟩, ⟨78, true, (220581/1000000)⟩, ⟨37, true, (395163/1000000)⟩, ⟨78, false, (513673/1000000)⟩, ⟨17, true, (38189/250000)⟩, ⟨27, false, (267719/500000)⟩, ⟨356, false, (22651/40000)⟩, ⟨478, true, (19621/200000)⟩, ⟨169, true, (96571/1000000)⟩, ⟨135, false, (43061/50000)⟩, ⟨79, true, (170823/1000000)⟩, ⟨38, true, (171211/500000)⟩, ⟨56, false, (6664/15625)⟩, ⟨47, true, (1509/10000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 32, 33, 34, 35, 41, 43, 45, 46, 52, 53, 59, 60, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 12, [43, 64, 81, 14, 55], ⟨139, true, (109339/1000000)⟩⟩, ⟨.polynomial 107, [84, 12, 81, 14, 39], ⟨368, true, (156623/1000000)⟩⟩, ⟨.polynomial 14, [39, 69, 22, 73, 52], ⟨48, true, (141141/1000000)⟩⟩, ⟨.polynomial 78, [80, 40, 14, 89, 21, 86, 61], ⟨268, true, (117727/1000000)⟩⟩, ⟨.polynomial 100, [71, 32, 11, 43, 75, 7, 33], ⟨345, true, (138913/1000000)⟩⟩, ⟨.polynomial 80, [74, 22, 39, 45, 4, 82, 56], ⟨369, true, (102981/1000000)⟩⟩, ⟨.polynomial 81, [39, 23, 11, 82, 71, 24, 58], ⟨789, true, (77/625)⟩⟩, ⟨.polynomial 25, [29, 40, 14, 46, 44, 75, 61], ⟨347, true, (140791/1000000)⟩⟩]
def state90 : List Endpoint := [⟨347, true, (140791/1000000)⟩, ⟨789, true, (77/625)⟩, ⟨369, true, (102981/1000000)⟩, ⟨345, true, (138913/1000000)⟩, ⟨268, true, (117727/1000000)⟩, ⟨48, true, (141141/1000000)⟩, ⟨368, true, (156623/1000000)⟩, ⟨139, true, (109339/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 26, [30, 73, 10, 0, 31, 76, 57], ⟨47, true, (18871/125000)⟩⟩, ⟨.polynomial 31, [21, 89, 11, 7, 32, 20, 67], ⟨689, true, (189593/1000000)⟩⟩, ⟨.polynomial 95, [31, 10, 5, 46, 32, 75, 66], ⟨379, true, (4661/25000)⟩⟩, ⟨.polynomial 35, [33, 72, 20, 17, 54, 21, 46], ⟨89, true, (221403/1000000)⟩⟩, ⟨.polynomial 82, [96, 20, 89], ⟨25, true, (378347/1000000)⟩⟩, ⟨.polynomial 104, [71, 96, 26], ⟨56, false, (17053/40000)⟩⟩, ⟨.polynomial 39, [97, 94, 12], ⟨38, true, (342623/1000000)⟩⟩, ⟨.polynomial 40, [18, 42, 77], ⟨58, true, (231481/500000)⟩⟩]
def state91 : List Endpoint := [⟨58, true, (231481/500000)⟩, ⟨38, true, (342623/1000000)⟩, ⟨56, false, (17053/40000)⟩, ⟨25, true, (378347/1000000)⟩, ⟨89, true, (221403/1000000)⟩, ⟨379, true, (4661/25000)⟩, ⟨689, true, (189593/1000000)⟩, ⟨47, true, (18871/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 83, [61, 93, 48], ⟨235, false, (85059/125000)⟩⟩, ⟨.polynomial 46, [13, 90, 7], ⟨289, true, (1251/3125)⟩⟩, ⟨.polynomial 96, [88, 44, 19], ⟨135, true, (58491/125000)⟩⟩, ⟨.polynomial 48, [89, 8, 19], ⟨359, true, (193183/500000)⟩⟩, ⟨.polynomial 49, [21, 82, 44], ⟨158, true, (368757/1000000)⟩⟩, ⟨.polynomial 85, [83, 21, 14], ⟨589, true, (161563/500000)⟩⟩, ⟨.polynomial 86, [37, 53], ⟨79, true, (17097/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [83, 19, 103, 107, 25, 40, 1], ⟨569, true, (210521/1000000)⟩⟩]
def state92 : List Endpoint := [⟨569, true, (210521/1000000)⟩, ⟨79, true, (17097/100000)⟩, ⟨589, true, (161563/500000)⟩, ⟨158, true, (368757/1000000)⟩, ⟨359, true, (193183/500000)⟩, ⟨135, true, (58491/125000)⟩, ⟨289, true, (1251/3125)⟩, ⟨235, false, (85059/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 20, 104, 108, 54, 40, 48], ⟨167, true, (95443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 21, 105, 109, 2, 40, 18], ⟨679, true, (86447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 39, 34, 109, 23, 97, 93], ⟨468, true, (56271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [84, 25, 107, 110, 49, 11], ⟨56, true, (192349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [85, 26, 108, 111, 86, 35], ⟨356, false, (70781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [86, 27, 109, 112, 38, 10, 8], ⟨156, true, (27953/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [13, 100, 106, 71, 17, 52], ⟨57, true, (37351/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [14, 101, 107, 72, 84, 82], ⟨127, false, (696451/1000000)⟩⟩]
def state93 : List Endpoint := [⟨127, false, (696451/1000000)⟩, ⟨57, true, (37351/250000)⟩, ⟨156, true, (27953/125000)⟩, ⟨356, false, (70781/125000)⟩, ⟨56, true, (192349/1000000)⟩, ⟨468, true, (56271/500000)⟩, ⟨679, true, (86447/500000)⟩, ⟨167, true, (95443/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨127, false, (696451/1000000)⟩, ⟨57, true, (37351/250000)⟩, ⟨156, true, (27953/125000)⟩, ⟨356, false, (70781/125000)⟩, ⟨56, true, (192349/1000000)⟩, ⟨468, true, (56271/500000)⟩, ⟨679, true, (86447/500000)⟩, ⟨167, true, (95443/500000)⟩, ⟨569, true, (210521/1000000)⟩, ⟨79, true, (17097/100000)⟩, ⟨158, true, (368757/1000000)⟩, ⟨359, true, (193183/500000)⟩, ⟨135, true, (58491/125000)⟩, ⟨289, true, (1251/3125)⟩, ⟨235, false, (85059/125000)⟩, ⟨58, true, (231481/500000)⟩, ⟨38, true, (342623/1000000)⟩, ⟨56, false, (17053/40000)⟩, ⟨89, true, (221403/1000000)⟩, ⟨379, true, (4661/25000)⟩, ⟨689, true, (189593/1000000)⟩, ⟨47, true, (18871/125000)⟩, ⟨347, true, (140791/1000000)⟩, ⟨369, true, (102981/1000000)⟩, ⟨345, true, (138913/1000000)⟩, ⟨48, true, (141141/1000000)⟩, ⟨139, true, (109339/1000000)⟩, ⟨148, true, (129831/1000000)⟩, ⟨568, true, (72679/200000)⟩, ⟨356, true, (177439/500000)⟩, ⟨259, true, (79259/200000)⟩, ⟨258, true, (400823/1000000)⟩, ⟨125, true, (40937/100000)⟩, ⟨34, true, (179729/500000)⟩, ⟨35, true, (71483/100000)⟩, ⟨39, true, (299047/1000000)⟩, ⟨367, true, (84439/500000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨234, true, (26251/200000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (815208870337/1000000000000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 31, 36, 43, 45, 49, 50, 51, 53, 54, 55, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [14, 60, 66, 38, 32, 12], ⟨157, true, (1199/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [15, 61, 67, 39, 31, 12], ⟨579, true, (53483/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 9, 66, 67, 41, 64, 24], ⟨346, true, (86737/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 57, 39, 63, 19, 50, 73], ⟨78, false, (513623/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [49, 2, 60, 63, 37, 38, 39], ⟨37, true, (49403/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [50, 3, 61, 64, 30, 20, 23], ⟨78, true, (220831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [51, 4, 62, 65, 74, 37, 19], ⟨278, true, (107459/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [52, 5, 63, 66, 69, 19, 33], ⟨137, true, (51061/200000)⟩⟩]
def state94 : List Endpoint := [⟨137, true, (51061/200000)⟩, ⟨278, true, (107459/500000)⟩, ⟨78, true, (220831/1000000)⟩, ⟨37, true, (49403/125000)⟩, ⟨78, false, (513623/1000000)⟩, ⟨346, true, (86737/500000)⟩, ⟨579, true, (53483/500000)⟩, ⟨157, true, (1199/10000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [53, 6, 64, 67, 5, 37, 31], ⟨367, true, (6759/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [54, 7, 65, 68, 36, 19, 61], ⟨178, true, (156049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [55, 8, 66, 69, 15, 38, 30], ⟨678, true, (17753/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 1, 64, 10, 15, 52, 81], ⟨67, true, (57509/500000)⟩⟩, ⟨.polynomial 60, [0, 66], ⟨35, true, (178717/250000)⟩⟩, ⟨.polynomial 97, [87, 17, 80], ⟨25, true, (378349/1000000)⟩⟩, ⟨.polynomial 61, [87, 86, 11], ⟨34, true, (179737/500000)⟩⟩, ⟨.polynomial 64, [16, 9, 68], ⟨58, true, (92647/200000)⟩⟩]
def state95 : List Endpoint := [⟨58, true, (92647/200000)⟩, ⟨34, true, (179737/500000)⟩, ⟨25, true, (378349/1000000)⟩, ⟨35, true, (178717/250000)⟩, ⟨67, true, (57509/500000)⟩, ⟨678, true, (17753/100000)⟩, ⟨178, true, (156049/1000000)⟩, ⟨367, true, (6759/40000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨58, true, (92647/200000)⟩, ⟨34, true, (179737/500000)⟩, ⟨25, true, (378349/1000000)⟩, ⟨35, true, (178717/250000)⟩, ⟨678, true, (17753/100000)⟩, ⟨367, true, (6759/40000)⟩, ⟨137, true, (51061/200000)⟩, ⟨278, true, (107459/500000)⟩, ⟨37, true, (49403/125000)⟩, ⟨78, false, (513623/1000000)⟩, ⟨579, true, (53483/500000)⟩, ⟨157, true, (1199/10000)⟩, ⟨156, true, (27953/125000)⟩, ⟨356, false, (70781/125000)⟩, ⟨679, true, (86447/500000)⟩, ⟨569, true, (210521/1000000)⟩, ⟨79, true, (17097/100000)⟩, ⟨235, false, (85059/125000)⟩, ⟨38, true, (342623/1000000)⟩, ⟨56, false, (17053/40000)⟩, ⟨379, true, (4661/25000)⟩, ⟨47, true, (18871/125000)⟩, ⟨345, true, (138913/1000000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨236, false, (207197/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 14, 15, 18, 19, 22, 24, 25, 30, 32, 33, 35, 37, 40, 53, 54, 56, 58, 59, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 1, [46, 44, 12], ⟨125, true, (51203/125000)⟩⟩, ⟨.polynomial 66, [46, 8, 34], ⟨258, true, (200459/500000)⟩⟩, ⟨.polynomial 67, [48, 44, 17], ⟨259, true, (396521/1000000)⟩⟩, ⟨.polynomial 69, [46, 45, 17], ⟨279, true, (179447/500000)⟩⟩, ⟨.polynomial 90, [44, 10, 15], ⟨135, true, (93641/200000)⟩⟩, ⟨.polynomial 70, [45, 10, 39], ⟨356, true, (14199/40000)⟩⟩, ⟨.polynomial 91, [46, 26, 16], ⟨359, true, (193203/500000)⟩⟩, ⟨.polynomial 74, [41, 40, 11], ⟨568, true, (36353/100000)⟩⟩]
def state96 : List Endpoint := [⟨568, true, (36353/100000)⟩, ⟨359, true, (193203/500000)⟩, ⟨356, true, (14199/40000)⟩, ⟨135, true, (93641/200000)⟩, ⟨279, true, (179447/500000)⟩, ⟨259, true, (396521/1000000)⟩, ⟨258, true, (200459/500000)⟩, ⟨125, true, (51203/125000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 3, [11, 56, 58, 8, 38], ⟨56, true, (481/2500)⟩⟩, ⟨.polynomial 4, [12, 50, 27, 31, 41], ⟨358, true, (68679/500000)⟩⟩, ⟨.polynomial 99, [12, 50, 13, 55, 27], ⟨57, true, (149409/1000000)⟩⟩, ⟨.polynomial 10, [10, 51, 56, 6, 28], ⟨157, true, (29993/250000)⟩⟩, ⟨.polynomial 94, [57, 5, 9, 52, 29], ⟨579, true, (53501/500000)⟩⟩, ⟨.polynomial 107, [63, 5, 61, 7, 32], ⟨368, true, (156737/1000000)⟩⟩, ⟨.polynomial 14, [32, 52, 14, 55, 42], ⟨48, true, (5649/40000)⟩⟩, ⟨.polynomial 78, [61, 33, 7, 68, 13, 65, 46], ⟨268, true, (117773/1000000)⟩⟩]
def state97 : List Endpoint := [⟨268, true, (117773/1000000)⟩, ⟨48, true, (5649/40000)⟩, ⟨368, true, (156737/1000000)⟩, ⟨579, true, (53501/500000)⟩, ⟨157, true, (29993/250000)⟩, ⟨57, true, (149409/1000000)⟩, ⟨358, true, (68679/500000)⟩, ⟨56, true, (481/2500)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 100, [54, 24, 6, 37, 57, 5, 25], ⟨345, true, (34747/250000)⟩⟩, ⟨.polynomial 95, [18, 4, 0, 33, 20, 53, 46], ⟨379, true, (23317/125000)⟩⟩, ⟨.polynomial 108, [69, 66, 2], ⟨28, true, (303773/1000000)⟩⟩, ⟨.polynomial 39, [69, 67, 5], ⟨38, true, (342737/1000000)⟩⟩, ⟨.polynomial 83, [46, 66, 33], ⟨235, false, (136089/200000)⟩⟩, ⟨.polynomial 48, [61, 3, 8], ⟨359, true, (193269/500000)⟩⟩, ⟨.polynomial 109, [61, 59, 10], ⟨145, true, (76493/250000)⟩⟩, ⟨.polynomial 110, [62, 59, 10], ⟨459, true, (146501/500000)⟩⟩]
def state98 : List Endpoint := [⟨459, true, (146501/500000)⟩, ⟨145, true, (76493/250000)⟩, ⟨359, true, (193269/500000)⟩, ⟨235, false, (136089/200000)⟩, ⟨38, true, (342737/1000000)⟩, ⟨28, true, (303773/1000000)⟩, ⟨379, true, (23317/125000)⟩, ⟨345, true, (34747/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨459, true, (146501/500000)⟩, ⟨145, true, (76493/250000)⟩, ⟨359, true, (193269/500000)⟩, ⟨235, false, (136089/200000)⟩, ⟨38, true, (342737/1000000)⟩, ⟨28, true, (303773/1000000)⟩, ⟨48, true, (5649/40000)⟩, ⟨56, true, (481/2500)⟩, ⟨356, true, (14199/40000)⟩, ⟨279, true, (179447/500000)⟩, ⟨259, true, (396521/1000000)⟩, ⟨35, true, (178717/250000)⟩, ⟨235, true, (403227/1000000)⟩, ⟨237, true, (217227/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 9, 15, 18, 20, 21, 27, 47, 48, 49, 51, 55, 58, 59, 60, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 76, 77] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 111, [1], ⟨134, false, (173507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [17, 9, 8, 30, 7, 23, 21], ⟨468, true, (56291/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [5, 23, 27, 15, 12, 4], ⟨579, true, (6689/62500)⟩⟩]
def state99 : List Endpoint := [⟨579, true, (6689/62500)⟩, ⟨468, true, (56291/500000)⟩, ⟨134, false, (173507/250000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-342737/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-178717/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-61061/200000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-403227/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-396521/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((173507/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((353499/500000),[]), (1,[3, 12])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-56291/500000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-179447/500000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-14199/40000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor19 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor20 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-303773/1000000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-6689/62500),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (342737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((342737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (178717/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((178717/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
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
  · have he := hb (⟨259, true, (396521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((396521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (173507/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((173507/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (146501/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((146501/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (56291/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((56291/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (179447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((179447/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (14199/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((14199/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (303773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((303773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (6689/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((6689/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((249457/1000000),(477611/1000000)), ((78087/500000),(9901/25000)), ((635369/1000000),(23387/31250)), ((50801/100000),(77821/125000)), ((272557/500000),(23387/31250)), ((40751/62500),(422473/500000)), ((241593/1000000),(52783/125000)), ((109603/500000),(365141/1000000)), ((10551/20000),(8757/12500)), ((360583/500000),(835519/1000000)), ((921237/1000000),1), ((126479/500000),(91879/250000)), ((78087/500000),(3001/10000)), ((50219/62500),1)]

def box0 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(7359/15625)), ((26871/50000),(433073/500000)), ((53059/125000),(874203/1000000)), ((520153/1000000),(874203/1000000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((1239/10000),(231809/500000)), ((52461/125000),(220/251)), ((132659/250000),(220/251)), ((738741/1000000),1), ((179419/1000000),(31657/55000)), ((7727/62500),(238841/500000)), ((703799/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(179419/1000000)⟩, ⟨1,2,true,(26871/50000)⟩, ⟨2,0,false,(263431/500000)⟩, ⟨3,1,false,(7359/15625)⟩, ⟨4,4,true,(520153/1000000)⟩, ⟨4,12,false,(238841/500000)⟩, ⟨5,2,false,(433073/500000)⟩, ⟨5,10,true,(738741/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(7359/15625)), ((26871/50000),(433073/500000)), ((53059/125000),(82409/125000)), ((520153/1000000),(874203/1000000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((501/4000),(431413/1000000)), ((427939/1000000),(220/251)), ((132659/250000),(220/251)), ((738741/1000000),1), ((179419/1000000),(515557/1000000)), ((7727/62500),(85969/200000)), ((703823/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(2607/3125)⟩, ⟨7,3,false,(82409/125000)⟩, ⟨7,12,false,(85969/200000)⟩, ⟨8,13,true,(703823/1000000)⟩, ⟨9,7,true,(501/4000)⟩, ⟨10,11,false,(515557/1000000)⟩, ⟨11,8,true,(427939/1000000)⟩, ⟨12,7,false,(431413/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(217871/500000)), ((26871/50000),(433073/500000)), ((53059/125000),(82409/125000)), ((520153/1000000),(433073/500000)), ((132783/250000),(8761/10000)), ((27079/125000),(514647/1000000)), ((501/4000),(431413/1000000)), ((241263/500000),(48763/62500)), ((150163/250000),(220/251)), ((211/250),1), ((179419/1000000),(515557/1000000)), ((7727/62500),(85969/200000)), ((703823/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(48763/62500)⟩, ⟨14,9,true,(150163/250000)⟩, ⟨15,8,true,(241263/500000)⟩, ⟨16,6,false,(514647/1000000)⟩, ⟨17,4,false,(433073/500000)⟩, ⟨18,1,false,(217871/500000)⟩, ⟨19,10,true,(754659/1000000)⟩, ⟨20,10,true,(211/250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((501/4000),(263431/500000)), ((125931/1000000),(217871/500000)), ((26871/50000),(806191/1000000)), ((85119/200000),(82409/125000)), ((520153/1000000),(806191/1000000)), ((132783/250000),(863749/1000000)), ((27079/125000),(514647/1000000)), ((501/4000),(431413/1000000)), ((241263/500000),(48763/62500)), ((150163/250000),(220/251)), ((211/250),1), ((179419/1000000),(229113/500000)), ((125931/1000000),(85969/200000)), ((703823/1000000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(501/4000)⟩, ⟨22,2,false,(806191/1000000)⟩, ⟨22,11,false,(229113/500000)⟩, ⟨23,4,false,(806191/1000000)⟩, ⟨24,5,false,(863749/1000000)⟩, ⟨25,12,true,(125931/1000000)⟩, ⟨26,1,true,(125931/1000000)⟩, ⟨27,3,true,(85119/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((92249/500000),(485049/1000000)), ((27383/200000),(217871/500000)), ((24527/40000),(806191/1000000)), ((85119/200000),(82409/125000)), ((520153/1000000),(806191/1000000)), ((72063/125000),(863749/1000000)), ((27079/125000),(514647/1000000)), ((501/4000),(431413/1000000)), ((241263/500000),(48763/62500)), ((150163/250000),(220/251)), ((211/250),1), ((184677/1000000),(229113/500000)), ((125931/1000000),(85969/200000)), ((703823/1000000),1)]
def cutGroup4 : List Cut := [⟨28,2,true,(538087/1000000)⟩, ⟨28,5,true,(72063/125000)⟩, ⟨29,0,true,(17089/125000)⟩, ⟨30,0,true,(92249/500000)⟩, ⟨31,1,true,(27383/200000)⟩, ⟨0,11,true,(184677/1000000)⟩, ⟨1,2,true,(24527/40000)⟩, ⟨2,0,false,(485049/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((92249/500000),(485049/1000000)), ((27383/200000),(100741/250000)), ((24527/40000),(201011/250000)), ((85119/200000),(323989/500000)), ((133359/250000),(806191/1000000)), ((72063/125000),(863749/1000000)), ((27079/125000),(514647/1000000)), ((501/4000),(431413/1000000)), ((241263/500000),(48763/62500)), ((150163/250000),(220/251)), ((431299/500000),1), ((184677/1000000),(209427/500000)), ((27383/200000),(40967/100000)), ((703823/1000000),1)]
def cutGroup5 : List Cut := [⟨32,12,true,(27383/200000)⟩, ⟨3,1,false,(100741/250000)⟩, ⟨4,4,true,(133359/250000)⟩, ⟨4,12,false,(40967/100000)⟩, ⟨5,2,false,(201011/250000)⟩, ⟨5,10,true,(431299/500000)⟩, ⟨5,11,false,(209427/500000)⟩, ⟨7,3,false,(323989/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((92249/500000),(485049/1000000)), ((27383/200000),(100741/250000)), ((24527/40000),(201011/250000)), ((85119/200000),(323989/500000)), ((133359/250000),(806191/1000000)), ((72063/125000),(215261/250000)), ((45983/200000),(514647/1000000)), ((36263/200000),(37771/100000)), ((241263/500000),(356463/500000)), ((150163/250000),(220/251)), ((431299/500000),1), ((184677/1000000),(209427/500000)), ((27383/200000),(99007/250000)), ((763783/1000000),1)]
def cutGroup6 : List Cut := [⟨7,12,false,(99007/250000)⟩, ⟨8,5,false,(215261/250000)⟩, ⟨8,13,true,(763783/1000000)⟩, ⟨9,7,true,(139403/1000000)⟩, ⟨33,7,true,(36263/200000)⟩, ⟨12,7,false,(37771/100000)⟩, ⟨34,6,true,(45983/200000)⟩, ⟨13,8,false,(356463/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((92249/500000),(485049/1000000)), ((27383/200000),(100741/250000)), ((24527/40000),(799267/1000000)), ((107753/250000),(323989/500000)), ((133359/250000),(799267/1000000)), ((72063/125000),(215261/250000)), ((45983/200000),(11247/25000)), ((36263/200000),(37771/100000)), ((495809/1000000),(356463/500000)), ((322917/500000),(220/251)), ((431299/500000),1), ((184677/1000000),(10189/25000)), ((27383/200000),(99007/250000)), ((763783/1000000),1)]
def cutGroup7 : List Cut := [⟨14,9,true,(322917/500000)⟩, ⟨15,8,true,(495809/1000000)⟩, ⟨16,6,false,(11247/25000)⟩, ⟨17,4,false,(201011/250000)⟩, ⟨18,3,true,(107753/250000)⟩, ⟨22,2,false,(799267/1000000)⟩, ⟨22,11,false,(10189/25000)⟩, ⟨23,4,false,(799267/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((116861/500000),(485049/1000000)), ((148593/1000000),(100741/250000)), ((24527/40000),(799267/1000000)), ((431433/1000000),(323989/500000)), ((133359/250000),(799267/1000000)), ((593563/1000000),(107449/125000)), ((45983/200000),(11247/25000)), ((36263/200000),(37771/100000)), ((495809/1000000),(356463/500000)), ((322917/500000),(220/251)), ((431299/500000),1), ((126479/500000),(10189/25000)), ((68879/500000),(99007/250000)), ((763783/1000000),1)]
def cutGroup8 : List Cut := [⟨24,5,false,(107449/125000)⟩, ⟨25,12,true,(68879/500000)⟩, ⟨26,1,true,(68879/500000)⟩, ⟨27,3,true,(431433/1000000)⟩, ⟨28,5,true,(593563/1000000)⟩, ⟨30,0,true,(116861/500000)⟩, ⟨31,1,true,(148593/1000000)⟩, ⟨0,11,true,(126479/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((116861/500000),(477611/1000000)), ((148593/1000000),(9901/25000)), ((635369/1000000),(764569/1000000)), ((50801/100000),(323989/500000)), ((272557/500000),(799267/1000000)), ((615703/1000000),(107449/125000)), ((45983/200000),(11247/25000)), ((36263/200000),(37771/100000)), ((495809/1000000),(356463/500000)), ((322917/500000),(220/251)), ((431299/500000),1), ((126479/500000),(10189/25000)), ((148593/1000000),(99007/250000)), ((763783/1000000),1)]
def cutGroup9 : List Cut := [⟨1,2,true,(635369/1000000)⟩, ⟨2,0,false,(477611/1000000)⟩, ⟨2,5,true,(615703/1000000)⟩, ⟨32,12,true,(148593/1000000)⟩, ⟨3,1,false,(9901/25000)⟩, ⟨4,4,true,(272557/500000)⟩, ⟨5,2,false,(764569/1000000)⟩, ⟨5,3,true,(50801/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((116861/500000),(477611/1000000)), ((148593/1000000),(9901/25000)), ((635369/1000000),(764569/1000000)), ((50801/100000),(77821/125000)), ((272557/500000),(799267/1000000)), ((615703/1000000),(53567/62500)), ((45983/200000),(54671/125000)), ((36263/200000),(37771/100000)), ((495809/1000000),(356463/500000)), ((322917/500000),(835519/1000000)), ((921237/1000000),1), ((126479/500000),(196463/500000)), ((148593/1000000),(3001/10000)), ((50219/62500),1)]
def cutGroup10 : List Cut := [⟨5,10,true,(921237/1000000)⟩, ⟨5,11,false,(196463/500000)⟩, ⟨7,3,false,(77821/125000)⟩, ⟨7,12,false,(3001/10000)⟩, ⟨8,5,false,(53567/62500)⟩, ⟨8,13,true,(50219/62500)⟩, ⟨35,9,false,(835519/1000000)⟩, ⟨36,6,false,(54671/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((249457/1000000),(477611/1000000)), ((148593/1000000),(9901/25000)), ((635369/1000000),(764569/1000000)), ((50801/100000),(77821/125000)), ((272557/500000),(799267/1000000)), ((615703/1000000),(53567/62500)), ((241593/1000000),(52783/125000)), ((109603/500000),(365141/1000000)), ((515171/1000000),(8757/12500)), ((360583/500000),(835519/1000000)), ((921237/1000000),1), ((126479/500000),(196463/500000)), ((148593/1000000),(3001/10000)), ((50219/62500),1)]
def cutGroup11 : List Cut := [⟨11,8,true,(515171/1000000)⟩, ⟨33,7,true,(109603/500000)⟩, ⟨12,0,true,(249457/1000000)⟩, ⟨12,7,false,(365141/1000000)⟩, ⟨34,6,true,(241593/1000000)⟩, ⟨13,8,false,(8757/12500)⟩, ⟨14,9,true,(360583/500000)⟩, ⟨16,6,false,(52783/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((249457/1000000),(477611/1000000)), ((148593/1000000),(9901/25000)), ((635369/1000000),(23387/31250)), ((50801/100000),(77821/125000)), ((272557/500000),(23387/31250)), ((615703/1000000),(422473/500000)), ((241593/1000000),(52783/125000)), ((109603/500000),(365141/1000000)), ((10551/20000),(8757/12500)), ((360583/500000),(835519/1000000)), ((921237/1000000),1), ((126479/500000),(91879/250000)), ((78087/500000),(3001/10000)), ((50219/62500),1)]
def cutGroup12 : List Cut := [⟨37,4,false,(785017/1000000)⟩, ⟨37,8,true,(10551/20000)⟩, ⟨17,4,false,(764569/1000000)⟩, ⟨22,2,false,(23387/31250)⟩, ⟨22,11,false,(91879/250000)⟩, ⟨23,4,false,(23387/31250)⟩, ⟨24,5,false,(422473/500000)⟩, ⟨25,12,true,(78087/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨26,1,true,(78087/500000)⟩, ⟨28,5,true,(40751/62500)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  exact coordinate_bounds p hbox hs hstate99


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-81342195969/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((53219405071/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1775049051/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-96298357329/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-56490498957/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1290333227/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3547704729/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-34957033769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-133419123691/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4371436927/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-36029839809/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((149720863/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-14129153151/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-67677883671/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-316002964807/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((54259603569/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-95772037063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-256176393/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-188880526729/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((128243577/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) false) :: tb19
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
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨38, false, (81532009989/200000000000)⟩, ⟨35, false, (23387/31250)⟩, ⟨567, true, (93/1000)⟩, ⟨78, true, (56490498957/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨37, true, (81342195969/200000000000)⟩, ⟨36, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (0,3,8) true (81532009989/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((81532009989/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (23387/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((23387/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,8) false (56490498957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-56490498957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (81342195969/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-81342195969/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(-1,[36, 78]), (-1,[37, 68]), (1,[38, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

def clauses : List Clause := [C0.clause, C1.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 2], ⟨67, false, (74267/500000)⟩⟩, ⟨.polynomial 1, [7, 4, 6, 5, 0], ⟨38, true, (215749/500000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (215749/500000)⟩, ⟨67, false, (74267/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,3,8))
    (l := 0) (u := 2) (low := (215749/500000)) (high := (81532009989/200000000000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpppp
